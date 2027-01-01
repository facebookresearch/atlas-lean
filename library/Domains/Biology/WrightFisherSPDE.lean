/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Countable
import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.BoundedContinuousFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Weak well-posedness of the Wright–Fisher SPDE with irregular drift

The one-dimensional Wright–Fisher stochastic heat equation for an allele frequency field
`uₜ(x) ∈ [0, 1]`: the drift is a power series with a possible jump at `1`, and the noise
is space-time white noise scaled by `√(u (1 - u))`. For `f ∈ C(ℝ, [0, 1])` and a drift with
`b(0) ≥ 0 ≥ b(1)` satisfying a radius condition on its coefficients, a `[0, 1]`-valued
continuous weak (mild) solution exists and its law on path space is unique.

## Main definitions

All names are in the namespace `WantedExt.Biology.WrightFisherSPDEWanted`.

* `WantedExt.Biology.WrightFisherSPDEWanted.drift`: the drift
  `b(z) = ∑ k, b k * z ^ k + binf * 𝟙_{1}(z)`.
* `WantedExt.Biology.WrightFisherSPDEWanted.satisfiesRadiusCondition`: the condition
  `b 1 ≤ -∑_{k ∈ N̄, k ≠ 1} |b k| * R ^ (k - 1)`.
* `WantedExt.Biology.WrightFisherSPDEWanted.IsWhiteNoise`,
  `WantedExt.Biology.WrightFisherSPDEWanted.IsWalshIntegral`: space-time white noise adapted to a
  filtration, and the stochastic integral against it.
* `WantedExt.Biology.WrightFisherSPDEWanted.IsMildSolution`: mild solutions of the equation.
* `WantedExt.Biology.WrightFisherSPDEWanted.solutionLaw`: the law of a solution on path space.

## Main results

* `WantedExt.Biology.WrightFisherSPDEWanted.weaklyWellPosed_wrightFisherSPDE`: a mild solution
  exists, and any two mild solutions have the same law.

## Proof

* Uniqueness. An Itô formula turns the mild equation into a closed hierarchy of equations for the
  moments `E[G ∏ uₜ(xᵢ)]` (in the proof, the bare `IsWalshIntegral` predicate is paired with
  measurability whenever uniqueness of the stochastic integral is invoked). A comparison principle
  bounds the difference of two solutions of the hierarchy by an analytic comparison function
  constructed in Lean as a limit of moments of driftless solutions with constant initial data
  (interpreted heuristically in the paper as the expected particle count of coalescing Brownian
  motions, though Lean does not construct that particle system). This comparison function stays
  bounded via an estimate for `E[exp(-∫ (1 - uₛ) w)]` with an explicit supersolution `w` of
  `∂w = w''/2 - w²/4`. So the moments agree, and they determine the law on path space.
* Existence for a Lipschitz drift. An explicit scheme with clipped noise keeps its values in
  `[0, 1]`. Uniform moment bounds, compactness of the joint laws with the noise and a continuous
  modification give a limit, which solves the mild equation.
* Existence in general. The drift is a limit of polynomial drifts in which `z ^ m` replaces the
  indicator of `1`. The bound on the number of particles shows that `E[uₜ(x) ^ j - uₜ(x) ^ m]` is
  small uniformly in `m ≥ j`, so the drift terms converge.

## References

* Clayton Barnes, Leonid Mytnik and Zhenyao Sun, "Wright–Fisher stochastic heat equations with
  irregular drifts", Probab. Theory Related Fields 194 (2026), 1711–1786,
  https://doi.org/10.1007/s00440-025-01398-1. Numbering follows the arXiv version,
  arXiv:2402.11160 (2024): Theorem 1.1, Theorem 1.4 and Proposition 2.2,
  https://doi.org/10.48550/arXiv.2402.11160.
-/

@[expose] public section

namespace WantedExt.Biology.WrightFisherSPDEWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- The one-dimensional heat kernel `p_t(x) = exp(-x ^ 2 / (2t)) / √(2πt)`, with junk value `0` at
`t = 0` where the kernel is singular. The mild equation only sees it for `s < t`, where it agrees
with the paper's formula (at and beyond the diagonal the totalized value is `0`, so the integrands
vanish there). Barnes, Mytnik and Sun (Probab. Theory Related Fields 194, 2026, eq. (1.6)) define
`p_t(x) = e^{-x²/(2t)} / √(2πt)` for `t > 0`. -/
noncomputable def heatKernel (t x : ℝ) : ℝ :=
  if t = 0 then 0 else Real.exp (-x ^ 2 / (2 * t)) / Real.sqrt (2 * Real.pi * t)

/-- The Wright–Fisher noise coefficient `σ(z) = √(z (1 - z))`. -/
noncomputable def wfNoise (z : ℝ) : ℝ := Real.sqrt (z * (1 - z))

/-- The power-series part `∑ k, b k * z ^ k` of the drift. The sum is totalized to `0` when it does
not converge; the theorem assumes `Summable b`, under which this is the paper's series on `[0, 1]`.
Barnes, Mytnik and Sun (Probab. Theory Related Fields 194, 2026, eq. (1.2)) use it for `z ∈ [0, 1]`.
-/
noncomputable def driftSeries (b : ℕ → ℝ) (z : ℝ) : ℝ := ∑' k, b k * z ^ k

/-- The drift `b(z) = ∑ k, b k * z ^ k + binf * 𝟙_{1}(z)` on `[0, 1]`, where `binf` is
the coefficient `b∞` (the possible jump at `1`). -/
noncomputable def drift (b : ℕ → ℝ) (binf z : ℝ) : ℝ :=
  driftSeries b z + binf * (if z = 1 then 1 else 0)

/-- The finite-`k` weight `R ^ (k - 1)` in the radius condition: `R⁻¹` at `k = 0`. -/
noncomputable def clzWeightFin (R : ℝ) (k : ℕ) : ℝ≥0∞ :=
  if k = 0 then ENNReal.ofReal R⁻¹ else ENNReal.ofReal (R ^ (k - 1))

/-- The radius-condition sum `∑_{k ∈ N̄, k ≠ 1} |b k| * R ^ (k - 1)`, valued in `[0, ∞]`.
The `k = ∞` term is `|binf|` at `R = 1` and `∞` (when `binf ≠ 0`) at `R > 1`: the limit of
the finite weights. Hence when `binf ≠ 0` the sum is finite only for `R = 1`, as the
paper's proof uses (its `R = 1` case gives `μ + b₁ ≤ 0`, while for `R > 1` one has
`b∞ = 0`). -/
noncomputable def clzSum (b : ℕ → ℝ) (binf R : ℝ) : ℝ≥0∞ :=
  (∑' k : { k : ℕ // k ≠ 1 }, ENNReal.ofReal |b ↑k| * clzWeightFin R ↑k)
    + ENNReal.ofReal |binf| * (if R = 1 then 1 else ⊤)

/-- The paper's radius condition: the sum `clzSum` converges in `[0, ∞]` and `b 1 ≤ -(its value)`.
Finiteness is stated explicitly since `ENNReal.toReal ⊤ = 0`. Barnes, Mytnik and Sun (Probab. Theory
Related Fields 194, 2026, eq. (1.3)) ask for it for some `R ≥ 1`. -/
def satisfiesRadiusCondition (b : ℕ → ℝ) (binf R : ℝ) : Prop :=
  clzSum b binf R ≠ ⊤ ∧ b 1 ≤ -(clzSum b binf R).toReal

/-- A space-time set is admissible if it is Borel with finite volume. -/
def IsAdmissible (A : Set (ℝ × ℝ)) : Prop := MeasurableSet A ∧ volume A < ⊤

/-- Space-time white noise on `ℝ × ℝ` (all times), adapted to a filtration: a centered
Gaussian family indexed by admissible sets with covariance `E[W(A) W(B)] = |A ∩ B|`, where each
`W(A)` with `A ⊆ (-∞, t] × ℝ` is `Fₜ`-measurable, and each `W(A)` with
`A ⊆ (t, ∞) × ℝ` is independent of `Fₜ` (Walsh's martingale-measure property, so that
elementary integrands cannot anticipate the noise; the Itô isometry follows, deferred). The
joint Gaussian law together with the covariance pins every finite-dimensional
distribution (independence over disjoint sets follows; deferred). -/
def IsWhiteNoise {Ω : Type*} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (W : Set (ℝ × ℝ) → Ω → ℝ) : Prop :=
  (∀ A, IsAdmissible A → Measurable (W A)) ∧
    IsGaussianProcess (fun I : { A : Set (ℝ × ℝ) // IsAdmissible A } => W I.val) P ∧
    (∀ A, IsAdmissible A → MemLp (W A) 2 P) ∧
    (∀ A, IsAdmissible A → ∫ ω, W A ω ∂P = 0) ∧
    (∀ A B, IsAdmissible A →
      IsAdmissible B →
        Integrable (fun ω => W A ω * W B ω) P ∧
          ∫ ω, W A ω * W B ω ∂P = (volume (A ∩ B)).toReal) ∧
    (∀ t : ℝ≥0, ∀ A, IsAdmissible A →
      A ⊆ Set.Iic (t : ℝ) ×ˢ Set.univ → @StronglyMeasurable Ω ℝ _ (F.seq t) (W A)) ∧
    ∀ t : ℝ≥0, ∀ A, IsAdmissible A →
      A ⊆ Set.Ioi (t : ℝ) ×ˢ Set.univ →
        Indep (MeasurableSpace.comap (W A) inferInstance) (F.seq t) P

/-- An elementary predictable integrand: a formal finite sum of terms
`a j * 𝟙_{(s j, t j] × B j}`, where each coefficient `a j` is bounded and
`F_{s j}`-measurable and each spatial set `B j` is Borel with finite volume. -/
structure WalshElementary {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) where
  /-- The number of terms. -/
  n : ℕ
  /-- The left time endpoints. -/
  start : Fin n → ℝ≥0
  /-- The right time endpoints. -/
  stop : Fin n → ℝ≥0
  /-- The endpoints are ordered (empty intervals contribute nothing). -/
  le : ∀ j, start j ≤ stop j
  /-- The spatial sets. -/
  spatial : Fin n → Set ℝ
  /-- Each spatial set is Borel. -/
  spatialMeas : ∀ j, MeasurableSet (spatial j)
  /-- Each spatial set has finite volume. -/
  spatialFin : ∀ j, volume (spatial j) < ⊤
  /-- The random coefficients. -/
  coeff : Fin n → Ω → ℝ
  /-- Each coefficient is measurable with respect to its left endpoint's σ-algebra. -/
  coeffMeas : ∀ j, @StronglyMeasurable Ω ℝ _ (F.seq (start j)) (coeff j)
  /-- Each coefficient is bounded. -/
  coeffBdd : ∀ j, ∃ C, ∀ ω, |coeff j ω| ≤ C

/-- For an elementary integrand `E = ∑ j, a j 1_{(s j, t j] × B j}`, the function
`(s, y, ω) ↦ ∑ j, a j(ω) 1_{(s j, t j] × B j}(s, y)`. -/
noncomputable def WalshElementary.toProcess {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} (E : WalshElementary F) : ℝ × ℝ → Ω → ℝ := fun p ω =>
  ∑ j : Fin E.n, E.coeff j ω *
    Set.indicator (Set.Ioc (E.start j : ℝ) (E.stop j : ℝ) ×ˢ E.spatial j)
      (fun _ => 1) p

/-- The Walsh integral of an elementary integrand:
`∑ j, a j * W((s j, t j] × B j)`. -/
noncomputable def WalshElementary.integral {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} (E : WalshElementary F)
    (W : Set (ℝ × ℝ) → Ω → ℝ) : Ω → ℝ := fun ω =>
  ∑ j : Fin E.n,
    E.coeff j ω * W (Set.Ioc (E.start j : ℝ) (E.stop j : ℝ) ×ˢ E.spatial j) ω

/-- The Walsh stochastic integral: `Z` is the integral of `H` against `W` if `Z` is the
`L²(P)` limit of the elementary integrals along a sequence of elementary integrands
converging to `H` in `L²(P ⊗ Leb)` on time-space. Both limits measure the full
two-sided squared error: the square sits inside `ENNReal.ofReal`, which is exact on
nonnegative arguments. This characterizes the integral (limits in `L²` are unique; the
Itô isometry for elementary integrands shows every such limit agrees with the isometry
extension; both deferred). -/
def IsWalshIntegral {Ω : Type*} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (W : Set (ℝ × ℝ) → Ω → ℝ)
    (H : ℝ × ℝ → Ω → ℝ) (Z : Ω → ℝ) : Prop :=
  ∃ E : ℕ → WalshElementary F,
    Tendsto (fun n => ∫⁻ ω, ∫⁻ p,
        ENNReal.ofReal (((E n).toProcess p ω - H p ω) ^ 2) ∂volume ∂P) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫⁻ ω,
        ENNReal.ofReal (((E n).integral W ω - Z ω) ^ 2) ∂P) atTop (𝓝 0)

/-- The deterministic heat-flow term `∫ p_t(x - y) f(y) dy` of the mild equation. The
Bochner integral is totalized to `0` when the integrand is not integrable; for a
`[0, 1]`-valued continuous `f` the integrand is bounded continuous (deferred). -/
noncomputable def heatFlow (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y, heatKernel t (x - y) * f y ∂volume

/-- The drift term `∫∫_{(0, t] × ℝ} p_{t-s}(x - y) b(u_s(y)) ds dy` of the mild equation
at fixed `ω`. Times `s` index `u` through `Real.toNNReal`, which is faithful on the
`(0, t]` range of the integral. The Bochner integral is totalized to `0` when the
integrand is not integrable. -/
noncomputable def driftTerm {Ω : Type*} (b : ℕ → ℝ) (binf : ℝ)
    (u : ℝ≥0 → ℝ → Ω → ℝ) (t : ℝ≥0) (x : ℝ) (ω : Ω) : ℝ :=
  ∫ p in Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ Set.univ,
    heatKernel ((t : ℝ) - p.1) (x - p.2) * drift b binf (u p.1.toNNReal p.2 ω) ∂volume

/-- The noise integrand `(s, y, ω) ↦ p_{t-s}(x - y) σ(u_s(y))` for the mild equation at
`(t, x)`, vanishing outside `(0, t] × ℝ` like the elementary integrands it is
approximated by (the heat kernel alone does not vanish for `s ≤ 0`). -/
noncomputable def noiseIntegrand {Ω : Type*}
    (u : ℝ≥0 → ℝ → Ω → ℝ) (t : ℝ≥0) (x : ℝ) : ℝ × ℝ → Ω → ℝ := fun p ω =>
  Set.indicator (Set.Ioc (0 : ℝ) (t : ℝ)) (fun _ => 1) p.1 *
    (heatKernel ((t : ℝ) - p.1) (x - p.2) * wfNoise (u p.1.toNNReal p.2 ω))

/-- The data of a candidate solution: a measurable space carrying a measure, a
filtration, a random field, and a set-indexed noise. `IsMildSolution` constrains this
data. -/
structure WFSPDESolution where
  /-- The sample space. -/
  Ω : Type*
  /-- Its measurable structure. -/
  mΩ : MeasurableSpace Ω
  /-- The probability law (a probability measure by `IsMildSolution`). -/
  P : @Measure Ω mΩ
  /-- The filtration. -/
  F : Filtration ℝ≥0 mΩ
  /-- The random field. -/
  u : ℝ≥0 → ℝ → Ω → ℝ
  /-- The set-indexed noise. -/
  W : Set (ℝ × ℝ) → Ω → ℝ

/-- The path of a solution at `ω`, as an element of `C([0, ∞), C(ℝ, [0, 1]))`. -/
noncomputable def solutionPath {Ω : Type*}
    (u : ℝ≥0 → ℝ → Ω → ℝ)
    (hcont : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => u p.1 p.2 ω)
    (hmem : ∀ t x ω, u t x ω ∈ Set.Icc (0 : ℝ) 1) :
    Ω → C(ℝ≥0, C(ℝ, Set.Icc (0 : ℝ) 1)) := fun ω =>
  let J : C(ℝ≥0 × ℝ, Set.Icc (0 : ℝ) 1) :=
    { toFun := fun p => ⟨u p.1 p.2 ω, hmem p.1 p.2 ω⟩
      continuous_toFun := (hcont ω).subtype_mk _ }
  J.curry

/-- The law of a solution on path space `C([0, ∞), C(ℝ, [0, 1]))` with its Borel
σ-algebra. -/
noncomputable def solutionLaw {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (u : ℝ≥0 → ℝ → Ω → ℝ)
    (hcont : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => u p.1 p.2 ω)
    (hmem : ∀ t x ω, u t x ω ∈ Set.Icc (0 : ℝ) 1) :
    @Measure C(ℝ≥0, C(ℝ, Set.Icc (0 : ℝ) 1)) (borel _) :=
  letI := borel C(ℝ≥0, C(ℝ, Set.Icc (0 : ℝ) 1))
  P.map (solutionPath u hcont hmem)

/-- A mild solution of the Wright–Fisher SPDE: a filtered probability space carrying an
adapted `[0, 1]`-valued continuous random field `u` with `u₀ = f` and an adapted
space-time white noise `W`, satisfying the mild equation almost surely for every
`(t, x) ∈ (0, ∞) × ℝ`. The path-measurability conjunct, automatic for adapted continuous
processes (deferred), is included so the law on path space is well-defined. -/
def IsMildSolution (b : ℕ → ℝ) (binf : ℝ) (f : ℝ → ℝ) (S : WFSPDESolution) : Prop :=
  letI := S.mΩ
  IsProbabilityMeasure S.P ∧
  IsWhiteNoise S.F S.P S.W ∧
  Adapted S.F (fun t ω x => S.u t x ω) ∧
  (∀ ω, Continuous fun p : ℝ≥0 × ℝ => S.u p.1 p.2 ω) ∧
  (∀ t x ω, S.u t x ω ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ x, ∀ᵐ ω ∂S.P, S.u 0 x ω = f x) ∧
  (∀ hcont : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => S.u p.1 p.2 ω,
    ∀ hmem : ∀ t x ω, S.u t x ω ∈ Set.Icc (0 : ℝ) 1,
    @Measurable _ _ S.mΩ (borel C(ℝ≥0, C(ℝ, Set.Icc (0 : ℝ) 1)))
      (solutionPath S.u hcont hmem)) ∧
  ∀ t : ℝ≥0, ∀ x : ℝ, 0 < (t : ℝ) →
    ∃ Z : S.Ω → ℝ, IsWalshIntegral S.F S.P S.W (noiseIntegrand S.u t x) Z ∧
      ∀ᵐ ω ∂S.P, S.u t x ω = heatFlow f ↑t x + driftTerm b binf S.u t x ω + Z ω

end WantedExt.Biology.WrightFisherSPDEWanted

end

namespace Domains.Biology.WrightFisherSPDE

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open WantedExt.Biology.WrightFisherSPDEWanted

/-! ### Definitions used in the proof -/

/-- heat average `p_r * g (x)`; `g x` at `r = 0` -/
private noncomputable def ha (r : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if r = 0 then g x else ∫ y, heatKernel r (x - y) * g y

/-- drift term with a general drift function `B` (`driftTerm b binf = dr (drift b binf)` by `rfl`)
-/
private noncomputable def dr {Ω : Type*} (B : ℝ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) (t : ℝ≥0) (x : ℝ)
    (ω : Ω) : ℝ :=
  ∫ p in Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ Set.univ,
    heatKernel ((t : ℝ) - p.1) (x - p.2) * B (u p.1.toNNReal p.2 ω) ∂volume

/-- mild solution with a general drift function -/
private structure Mild {Ω : Type*} [mΩ : MeasurableSpace Ω] (B f : ℝ → ℝ) (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (W : Set (ℝ × ℝ) → Ω → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  wn : IsWhiteNoise F P W
  adapted : ∀ t x, Measurable[F t] (u t x)
  cont : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => u p.1 p.2 ω
  mem : ∀ t x ω, u t x ω ∈ Set.Icc (0 : ℝ) 1
  init : ∀ x, ∀ᵐ ω ∂P, u 0 x ω = f x
  eq : ∀ t : ℝ≥0, ∀ x : ℝ, 0 < (t : ℝ) → ∃ Z : Ω → ℝ,
      IsWalshIntegral F P W (noiseIntegrand u t x) Z ∧
      ∀ᵐ ω ∂P, u t x ω = heatFlow f t x + dr B u t x ω + Z ω

/-- the martingale-problem form used downstream: conditional mean and covariance of the averaged
field `s ↦ ha (T - s) (u s) x`, `s ≤ T`. -/
private structure Sol {Ω : Type*} [mΩ : MeasurableSpace Ω] (B f : ℝ → ℝ) (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (u : ℝ≥0 → ℝ → Ω → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  adapted : ∀ t x, Measurable[F t] (u t x)
  cont : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => u p.1 p.2 ω
  mem : ∀ t x ω, u t x ω ∈ Set.Icc (0 : ℝ) 1
  init : ∀ x, ∀ᵐ ω ∂P, u 0 x ω = f x
  R1 : ∀ (T : ℝ) (x : ℝ) (s s' : ℝ≥0), 0 < T → s ≤ s' → (s' : ℝ) ≤ T →
    ∀ G : Ω → ℝ, Measurable[F s] G → (∀ ω, |G ω| ≤ 1) →
    ∫ ω, G ω * (ha (T - s') (fun y => u s' y ω) x - ha (T - s) (fun y => u s y ω) x) ∂P =
      ∫ r in (s : ℝ)..s', ∫ y, heatKernel (T - r) (x - y) * ∫ ω, G ω * B (u r.toNNReal y ω) ∂P
  R2 : ∀ (T : ℝ) (x x' : ℝ) (s s' : ℝ≥0), 0 < T → s ≤ s' → (s' : ℝ) ≤ T →
    ∀ G : Ω → ℝ, Measurable[F s] G → (∀ ω, |G ω| ≤ 1) →
    ∫ ω, G ω *
      ((ha (T - s') (fun y => u s' y ω) x - ha (T - s) (fun y => u s y ω) x
          - ∫ r in (s : ℝ)..s', ∫ y, heatKernel (T - r) (x - y) * B (u r.toNNReal y ω)) *
       (ha (T - s') (fun y => u s' y ω) x' - ha (T - s) (fun y => u s y ω) x'
          - ∫ r in (s : ℝ)..s', ∫ y, heatKernel (T - r) (x' - y) * B (u r.toNNReal y ω))) ∂P =
      ∫ r in (s : ℝ)..s', ∫ y, heatKernel (T - r) (x - y) * heatKernel (T - r) (x' - y) *
        ∫ ω, G ω * (u r.toNNReal y ω * (1 - u r.toNNReal y ω)) ∂P

/-- configuration of `n` points as a multiset -/
private def cf {n : ℕ} (x : Fin n → ℝ) : Multiset ℝ := Finset.univ.val.map x

/-- configuration without the point `j` -/
private def ce {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : Multiset ℝ := (Finset.univ.erase j).val.map x

/-- `n`-fold heat semigroup -/
private noncomputable def PP {n : ℕ} (r : ℝ) (ψ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ w : Fin n → ℝ, (∏ i, heatKernel r (x i - w i)) * ψ w

/-- weighted moment of a field -/
private noncomputable def mom {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (G : Ω → ℝ)
    (u : ℝ≥0 → ℝ → Ω → ℝ) (t : ℝ≥0) (L : Multiset ℝ) : ℝ :=
  ∫ ω, G ω * (L.map (fun x => u t x ω)).prod ∂P

/-- mild moment hierarchy on `[0, T]` with source `src` -/
private def Hier (T : ℝ) (a : ℝ → Multiset ℝ → ℝ) (src : ∀ n : ℕ, ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ) (t : ℝ), 0 < t → t ≤ T →
    a t (cf x) = PP t (fun w => a 0 (cf w)) x + (∫ s in (0 : ℝ)..t, PP (t - s) (src n s) x) +
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∫ s in (0 : ℝ)..t, PP (t - s)
        (fun w => heatKernel (t - s) (x j - w i) *
          (a s (ce w j) - a s (cf (Function.update w j (w i))))) x

/-- the universal "number of coalescing particles" function -/
private structure IsU (U : ℝ → Multiset ℝ → ℝ) (CU : ℝ) : Prop where
  C_nonneg : 0 ≤ CU
  nonneg : ∀ t L, 0 ≤ U t L
  le_card : ∀ t L, U t L ≤ L.card
  sub : ∀ t L L', U t (L + L') ≤ U t L + U t L'
  mono : ∀ t L L', U t L ≤ U t (L + L')
  zero : ∀ L, U 0 L = L.card
  meas : ∀ n : ℕ, Measurable (fun p : ℝ × (Fin n → ℝ) => U p.1 (cf p.2))
  hier : Hier 1 U (fun _ _ _ => 0)
  rep : ∀ t, 0 < t → t ≤ 1 → ∀ (k : ℕ) (x : ℝ), U t (Multiset.replicate k x) ≤ CU / Real.sqrt t

/-- the law of i.i.d. standard Gaussians -/
private noncomputable def gI : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

/-- a white noise on the canonical Gaussian space -/
private structure IsWN (w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ) : Prop where
  meas : ∀ A, IsAdmissible A → Measurable (w A)
  gauss : IsGaussianProcess (fun I : { A : Set (ℝ × ℝ) // IsAdmissible A } => w I.val) gI
  memLp : ∀ A, IsAdmissible A → MemLp (w A) 2 gI
  mean : ∀ A, IsAdmissible A → ∫ ω, w A ω ∂gI = 0
  cov : ∀ A B, IsAdmissible A → IsAdmissible B → Integrable (fun ω => w A ω * w B ω) gI ∧
    ∫ ω, w A ω * w B ω ∂gI = (volume (A ∩ B)).toReal

/-- (approximate) solutions driven by the canonical noise, with uniform moment bounds;
`r` is the grid error -/
private structure Apx {Ω : Type} [mΩ : MeasurableSpace Ω] (w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ) (f : ℝ →
    ℝ)
    (C : ℝ → ℝ) (r : ℝ) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (ξ : Ω → ℕ → ℝ)
    (u : ℝ≥0 → ℝ → Ω → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  xmeas : Measurable ξ
  law : P.map ξ = gI
  wn : IsWhiteNoise F P (fun A ω => w A (ξ ω))
  meas : Measurable (fun p : (ℝ≥0 × ℝ) × Ω => u p.1.1 p.1.2 p.2)
  adapted : ∀ t x, Measurable[F t] (u t x)
  mem : ∀ t x ω, u t x ω ∈ Set.Icc (0 : ℝ) 1
  init : ∀ x ω, u 0 x ω = f x
  mod : ∀ (T : ℝ) (t t' : ℝ≥0) (x x' : ℝ), (t : ℝ) ≤ T → (t' : ℝ) ≤ T →
    ∫ ω, ((u t x ω - ha t f x) - (u t' x' ω - ha t' f x')) ^ 16 ∂P ≤
      C T * (Real.sqrt |(t : ℝ) - t'| + |x - x'| + r) ^ 8

/-- the approximate mild equation along a sequence (`β j` = regularised drifts) -/
private def PL {Ω : ℕ → Type} [mΩ : ∀ n, MeasurableSpace (Ω n)] (w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ)
    (f : ℝ → ℝ)
    (β : ℕ → ℝ → ℝ) (P : ∀ n, Measure (Ω n)) (F : ∀ n, Filtration ℝ≥0 (mΩ n))
    (ξ : ∀ n, Ω n → ℕ → ℝ) (u : ∀ n, ℝ≥0 → ℝ → Ω n → ℝ) : Prop :=
  ∀ (t : ℝ≥0) (x : ℝ), 0 < (t : ℝ) → ∃ (E : ∀ n, WalshElementary (F n)) (η : ℕ → ℝ),
    Tendsto η atTop (𝓝 0) ∧
    Tendsto (fun n => ∫⁻ ω, ∫⁻ p,
      ENNReal.ofReal (((E n).toProcess p ω - noiseIntegrand (u n) t x p ω) ^ 2) ∂volume ∂(P n))
      atTop (𝓝 0) ∧
    ∀ (j : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
      ∫ ω, (u n t x ω - ha t f x - dr (β j) (u n) t x ω
        - (E n).integral (fun A ω => w A (ξ n ω)) ω) ^ 2 ∂(P n) ≤ η j + ε

/-- explicit supersolution of `∂w = ½ w'' - ¼ w²` with infinite initial mass at `0` -/
private noncomputable def ww (r y : ℝ) : ℝ := 14 / r * Real.exp (-y ^ 2 / (4 * r))

private noncomputable def XX {Ω : Type*} (u : ℝ≥0 → ℝ → Ω → ℝ) (t x s : ℝ) (ω : Ω) : ℝ :=
  ∫ y, ww (t - s) (x - y) * (1 - u s.toNNReal y ω)

/-- mesh parameters: time step, space step, clipping level of the noise, box size, slope of the
regularised noise coefficient -/
private structure Par where
  τ : ℝ
  h : ℝ
  lev : ℝ
  M : ℕ
  κ : ℝ

private structure Par.Ok (p : Par) (Lp : ℝ) : Prop where
  τ_pos : 0 < p.τ
  τ_le : p.τ ≤ 1
  h_pos : 0 < p.h
  lev_nonneg : 0 ≤ p.lev
  κ_nonneg : 0 ≤ p.κ
  drift : p.τ * Lp ≤ 1 / 2
  noise : p.κ * p.lev / p.h ≤ 1 / 2

private def cell (p : Par) (i : ℤ) : Set ℝ := Ioc (i * p.h) ((i + 1) * p.h)

private def tcell (p : Par) (k : ℕ) (i : ℤ) : Set (ℝ × ℝ) := Ioc (k * p.τ) ((k +
    1) * p.τ) ×ˢ cell p i

private def box (p : Par) : Finset ℤ := Finset.Ico (-(p.M : ℤ)) p.M

private noncomputable def clip (a z : ℝ) : ℝ := max (-a) (min a z)

/-- regularised noise coefficient -/
private noncomputable def sg (κ z : ℝ) : ℝ := min (wfNoise z) (min (κ * z) (κ * (1 - z)))

/-- clipped noise density on the `k`-th time step -/
private noncomputable def Tn (w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ) (p : Par) (k : ℕ) (y : ℝ) (ω : ℕ →
    ℝ) : ℝ :=
  ∑ i ∈ box p, Set.indicator (cell p i) (fun _ => clip p.lev (w (tcell p k i) ω) / p.h) y

/-- state after `k` steps -/
private noncomputable def st (w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ) (p : Par) (f β : ℝ → ℝ) : ℕ → ℝ → (ℕ →
    ℝ) → ℝ
  | 0, x, _ => f x
  | k + 1, x, ω => ha p.τ (fun y => st w p f β k y ω + p.τ * β (st w p f β k y ω)
      + sg p.κ (st w p f β k y ω) * Tn w p k y ω) x

/-- the interpolated scheme: heat flow between grid times -/
private noncomputable def uu (w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ) (p : Par) (f β : ℝ → ℝ) (t : ℝ≥0)
    (x : ℝ)
    (ω : ℕ → ℝ) : ℝ :=
  ha (t - ⌊(t : ℝ) / p.τ⌋₊ * p.τ) (fun y => st w p f β ⌊(t : ℝ) / p.τ⌋₊ y ω) x

/-- the mesh sequence -/
private noncomputable def par (Lp : ℝ) (n : ℕ) : Par where
  τ := ((n : ℝ) + 1) ^ (-6 : ℤ) / (1 + 2 * |Lp|)
  h := 1 / ((n : ℝ) + 1)
  lev := 1 / (2 * ((n : ℝ) + 1) ^ 2)
  M := (n + 1) ^ 2
  κ := (n : ℝ) + 1

/-! ### The heat kernel -/

private lemma hka_npos {t : ℝ} (ht : t ≤ 0) (x : ℝ) : heatKernel t x = 0 := by
  unfold heatKernel
  split_ifs
  · rfl
  · rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith [Real.pi_pos]), div_zero]

private lemma hka_pos_eq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatKernel t x = Real.exp (-x ^ 2 / (2 * t)) / Real.sqrt (2 * Real.pi * t) := by
  simp [heatKernel, ht.ne']

private lemma hka_gauss {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    heatKernel t (x - y) = gaussianPDFReal x t.toNNReal y := by
  rw [hka_pos_eq ht, gaussianPDFReal_def, div_eq_inv_mul]
  simp only [Real.coe_toNNReal t ht.le]
  congr 3
  ring

private lemma hka_nn {t : ℝ} (ht : 0 < t) : t.toNNReal ≠ 0 := (Real.toNNReal_pos.2 ht).ne'

private theorem hk_nonneg (t x : ℝ) : 0 ≤ heatKernel t x := by
  unfold heatKernel
  split_ifs <;> positivity

private theorem hk_pos {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 < heatKernel t x := by
  rw [hka_pos_eq ht]; positivity

private theorem hk_neg (t x : ℝ) : heatKernel t (-x) = heatKernel t x := by
  simp [heatKernel]

private theorem hk_sub_comm (t x y : ℝ) : heatKernel t (x - y) = heatKernel t (y - x) := by
  rw [← hk_neg, neg_sub]

private theorem hk_le {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatKernel t x ≤ 1 / Real.sqrt (2 * Real.pi * t) := by
  rw [hka_pos_eq ht]
  gcongr
  rw [Real.exp_le_one_iff, neg_div]
  have : 0 ≤ x ^ 2 / (2 * t) := by positivity
  linarith

private theorem hk_le_one_div_sqrt {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatKernel t x ≤ 1 / Real.sqrt t := by
  refine (hk_le ht x).trans ?_
  gcongr
  nlinarith [Real.pi_gt_three]

private theorem hk_meas : Measurable (fun p : ℝ × ℝ => heatKernel p.1 p.2) := by
  unfold heatKernel
  refine Measurable.ite (measurable_fst (measurableSet_singleton 0)) measurable_const ?_
  fun_prop

private theorem hk_contOn :
    ContinuousOn (fun p : ℝ × ℝ => heatKernel p.1 p.2) (Ioi 0 ×ˢ univ) := by
  have h0 : ∀ p : ℝ × ℝ, p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) → 0 < p.1 := fun p hp => hp.1
  have h1 : ContinuousOn (fun p : ℝ × ℝ => -p.2 ^ 2 / (2 * p.1)) (Ioi 0 ×ˢ univ) :=
    ContinuousOn.div₀ (continuous_snd.pow 2).neg.continuousOn
      (continuous_const.mul continuous_fst).continuousOn fun p hp => by
        have := h0 p hp; positivity
  have h2 : ContinuousOn (fun p : ℝ × ℝ => Real.sqrt (2 * Real.pi * p.1)) (Ioi 0 ×ˢ univ) := by
    fun_prop
  exact (h1.rexp.div₀ h2 fun p hp => by have := h0 p hp; positivity).congr
    fun p hp => hka_pos_eq (h0 p hp) _

private theorem hk_cont (t : ℝ) : Continuous (heatKernel t) := by
  unfold heatKernel
  split_ifs <;> fun_prop

private theorem hk_integrable (t x : ℝ) : Integrable (fun y => heatKernel t (x - y)) := by
  rcases le_or_gt t 0 with ht | ht
  · simp [hka_npos ht]
  · simp_rw [hka_gauss ht]
    exact integrable_gaussianPDFReal _ _

private theorem hk_integral {t : ℝ} (ht : 0 < t) (x : ℝ) : ∫ y, heatKernel t (x - y) = 1 := by
  simp_rw [hka_gauss ht]
  exact integral_gaussianPDFReal_eq_one _ (hka_nn ht)

private lemma hka_sq_id {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y z : ℝ) :
    heatKernel s (x - y) * heatKernel t (y - z) =
      heatKernel (s + t) (x - z) *
        heatKernel (s * t / (s + t)) ((t * x + s * z) / (s + t) - y) := by
  have hst : 0 < s + t := by positivity
  rw [hka_pos_eq hs, hka_pos_eq ht, hka_pos_eq hst, hka_pos_eq (by positivity), div_mul_div_comm,
    div_mul_div_comm, ← Real.exp_add, ← Real.exp_add, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity)]
  congr 2
  · field_simp
    ring
  · field_simp

private theorem hk_conv {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x z : ℝ) :
    ∫ y, heatKernel s (x - y) * heatKernel t (y - z) = heatKernel (s + t) (x - z) := by
  simp_rw [hka_sq_id hs ht]
  rw [integral_const_mul, hk_integral (by positivity), mul_one]

private theorem hk_sq {t : ℝ} (ht : 0 < t) (x x' : ℝ) :
    ∫ y, heatKernel t (x - y) * heatKernel t (x' - y) = heatKernel (2 * t) (x - x') := by
  simp_rw [hk_sub_comm t x']
  rw [hk_conv ht ht, two_mul]

private lemma hka_le_two {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (x x' : ℝ) :
    ∫ y, |heatKernel t (x - y) - heatKernel t' (x' - y)| ≤ 2 := by
  have h := hk_integrable t x
  have h' := hk_integrable t' x'
  calc _ ≤ ∫ y, (heatKernel t (x - y) + heatKernel t' (x' - y)) := by
        refine integral_mono (h.sub h').abs (h.add h') fun y => ?_
        have h1 := hk_nonneg t (x - y)
        have h2 := hk_nonneg t' (x' - y)
        exact abs_le.2 ⟨by linarith, by linarith⟩
    _ = 2 := by
        rw [integral_add h h', hk_integral ht, hk_integral ht']; norm_num

private lemma hka_mid {t : ℝ} (ht : 0 < t) (x x' y l : ℝ) (hl : 0 < l) :
    |heatKernel t (x - y) - heatKernel t (x' - y)| ≤
      (l + l⁻¹) / 2 * (heatKernel t (x - y) + heatKernel t (x' - y)) -
        (l - l⁻¹) * (Real.exp (-(x - x') ^ 2 / (8 * t)) * heatKernel t ((x + x') / 2 - y)) := by
  set N := (Real.sqrt (2 * Real.pi * t))⁻¹ with hN
  set a := Real.exp (-(x - y) ^ 2 / (4 * t))
  set b := Real.exp (-(x' - y) ^ 2 / (4 * t))
  have hN0 : 0 < N := by positivity
  have h1 : heatKernel t (x - y) = N * (a * a) := by
    rw [hka_pos_eq ht, div_eq_inv_mul, ← Real.exp_add]
    congr 2
    field_simp
    ring
  have h2 : heatKernel t (x' - y) = N * (b * b) := by
    rw [hka_pos_eq ht, div_eq_inv_mul, ← Real.exp_add]
    congr 2
    field_simp
    ring
  have h3 : Real.exp (-(x - x') ^ 2 / (8 * t)) * heatKernel t ((x + x') / 2 - y) =
      N * (a * b) := by
    rw [hka_pos_eq ht, div_eq_inv_mul (Real.exp (-((x + x') / 2 - y) ^ 2 / _)), mul_left_comm,
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    field_simp
    ring
  rw [h1, h2, h3]
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have key : |a * a - b * b| ≤ (l * (a - b) ^ 2 + l⁻¹ * (a + b) ^ 2) / 2 := by
    have e : l * (a - b) ^ 2 + l⁻¹ * (a + b) ^ 2 =
        l⁻¹ * ((l * (a - b)) ^ 2 + (a + b) ^ 2) := by field_simp
    have hli : l⁻¹ * l = 1 := inv_mul_cancel₀ hl.ne'
    have hi : 0 < l⁻¹ := by positivity
    rw [e]
    have p1 := mul_nonneg hi.le (sq_nonneg (l * (a - b) - (a + b)))
    have p2 := mul_nonneg hi.le (sq_nonneg (l * (a - b) + (a + b)))
    have q1 : l⁻¹ * (l * (a - b) - (a + b)) ^ 2 =
        l⁻¹ * ((l * (a - b)) ^ 2 + (a + b) ^ 2) - 2 * (l⁻¹ * l) * (a * a - b * b) := by ring
    have q2 : l⁻¹ * (l * (a - b) + (a + b)) ^ 2 =
        l⁻¹ * ((l * (a - b)) ^ 2 + (a + b) ^ 2) + 2 * (l⁻¹ * l) * (a * a - b * b) := by ring
    rw [q1, hli] at p1
    rw [q2, hli] at p2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [← mul_sub, abs_mul, abs_of_pos hN0]
  calc _ ≤ N * ((l * (a - b) ^ 2 + l⁻¹ * (a + b) ^ 2) / 2) := by gcongr
    _ = _ := by ring

/-- L¹ modulus in space and time -/
private theorem hk_L1_space {t : ℝ} (ht : 0 < t) (x x' : ℝ) :
    ∫ y, |heatKernel t (x - y) - heatKernel t (x' - y)| ≤ min 2 (|x - x'| / Real.sqrt t) := by
  refine le_min (hka_le_two ht ht x x') ?_
  rcases eq_or_ne x x' with rfl | hne
  · simp
  have h := hk_integrable t x
  have h' := hk_integrable t x'
  have hm := hk_integrable t ((x + x') / 2)
  have ha : Integrable (fun y => heatKernel t (x - y) + heatKernel t (x' - y)) := h.add h'
  set ρ := Real.exp (-(x - x') ^ 2 / (8 * t)) with hρ
  have hd : 0 < (x - x') ^ 2 := by have := sub_ne_zero.2 hne; positivity
  have hρ1 : ρ < 1 := by
    rw [hρ, Real.exp_lt_one_iff, neg_div]
    have : 0 < (x - x') ^ 2 / (8 * t) := by positivity
    linarith
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ2 : 1 - ρ ^ 2 ≤ (x - x') ^ 2 / (4 * t) := by
    have e : ρ ^ 2 = Real.exp (-((x - x') ^ 2 / (4 * t))) := by
      rw [hρ, sq, ← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [e]
    have := Real.add_one_le_exp (-((x - x') ^ 2 / (4 * t)))
    linarith
  set k := Real.sqrt (1 - ρ ^ 2) with hk
  have hk0 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hkp : 0 < k := Real.sqrt_pos.2 hk0
  have hks : k ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt hk0.le
  set l := k / (1 - ρ) with hl
  have h1ρ : 0 < 1 - ρ := by linarith
  have hlp : 0 < l := by positivity
  have hli : l⁻¹ = k / (1 + ρ) := by
    rw [hl, inv_div, div_eq_div_iff hkp.ne' (by positivity)]
    nlinarith
  have key : ∫ y, |heatKernel t (x - y) - heatKernel t (x' - y)| ≤
      (l + l⁻¹) - (l - l⁻¹) * ρ := by
    calc _ ≤ ∫ y, ((l + l⁻¹) / 2 * (heatKernel t (x - y) + heatKernel t (x' - y)) -
          (l - l⁻¹) * (ρ * heatKernel t ((x + x') / 2 - y))) :=
          integral_mono (h.sub h').abs ((ha.const_mul _).sub
            ((hm.const_mul _).const_mul _)) fun y => hka_mid ht x x' y l hlp
      _ = _ := by
          rw [integral_sub (ha.const_mul _) ((hm.const_mul _).const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul, integral_add h h',
            hk_integral ht, hk_integral ht, hk_integral ht]
          ring
  have e : (l + l⁻¹) - (l - l⁻¹) * ρ = 2 * k := by
    have e1 : l * (1 - ρ) = k := div_mul_cancel₀ _ h1ρ.ne'
    have e2 : l⁻¹ * (1 + ρ) = k := by rw [hli]; exact div_mul_cancel₀ _ (by positivity)
    linear_combination e1 + e2
  rw [e] at key
  refine key.trans ?_
  have : k ≤ |x - x'| / Real.sqrt t / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, hρ2.trans (le_of_eq ?_)⟩
    rw [div_pow, div_pow, sq_abs, Real.sq_sqrt ht.le]
    field_simp
    norm_num
  linarith

private lemma hka_time {t t' : ℝ} (ht : 0 < t) (htt : t ≤ t') (z : ℝ) :
    Real.sqrt (t / t') * heatKernel t z ≤ heatKernel t' z := by
  have ht' : 0 < t' := ht.trans_le htt
  rw [hka_pos_eq ht, hka_pos_eq ht']
  have e : Real.sqrt (t / t') * (Real.exp (-z ^ 2 / (2 * t)) / Real.sqrt (2 * Real.pi * t)) =
      Real.exp (-z ^ 2 / (2 * t)) / Real.sqrt (2 * Real.pi * t') := by
    have h0 : Real.sqrt (2 * Real.pi * t) = Real.sqrt (t / t') * Real.sqrt (2 * Real.pi * t') := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    have h1 : 0 < Real.sqrt (t / t') := by positivity
    rw [h0]
    field_simp
  rw [e]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.sqrt_nonneg _)
  rw [neg_div, neg_div]
  exact neg_le_neg (by gcongr)

private theorem hk_L1_time {t t' : ℝ} (ht : 0 < t) (htt : t ≤ t') (x : ℝ) :
    ∫ y, |heatKernel t (x - y) - heatKernel t' (x - y)| ≤ min 2 ((t' - t) / t) := by
  have ht' : 0 < t' := ht.trans_le htt
  refine le_min (hka_le_two ht ht' x x) ?_
  have h := hk_integrable t x
  have h' := hk_integrable t' x
  set c := Real.sqrt (t / t') with hc
  have hc0 : 0 < c := by positivity
  have hc2 : c ^ 2 = t / t' := Real.sq_sqrt (by positivity)
  have hc1 : c ≤ 1 := Real.sqrt_le_one.2 ((div_le_one ht').2 htt)
  calc _ ≤ ∫ y, ((1 - 2 * c) * heatKernel t (x - y) + heatKernel t' (x - y)) := by
        refine integral_mono (h.sub h').abs ((h.const_mul _).add h') fun y => ?_
        have h1 := hka_time ht htt (x - y)
        have h2 := hk_nonneg t (x - y)
        have h3 := mul_nonneg (sub_nonneg.2 hc1) h2
        exact abs_le.2 ⟨by linarith, by linarith⟩
    _ = 2 * (1 - c) := by
        rw [integral_add (h.const_mul _) h', integral_const_mul, hk_integral ht,
          hk_integral ht']
        ring
    _ ≤ _ := by
        have e : (t' - t) / t = (1 - c ^ 2) / c ^ 2 := by
          rw [hc2]
          field_simp
        rw [e, le_div_iff₀ (by positivity)]
        nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hc1),
          mul_nonneg (mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hc1)) hc0.le]

/-- mass near the centre -/
private theorem hk_tail {t : ℝ} (ht : 0 < t) (x a : ℝ) (ha : 0 < a) :
    ∫ y in {y | a ≤ |x - y|}, heatKernel t (x - y) ≤ t / a ^ 2 := by
  simp_rw [hka_gauss ht]
  have h := meas_ge_le_variance_div_sq (memLp_id_gaussianReal (μ := x) (v := t.toNNReal) 2) ha
  simp only [variance_id_gaussianReal, id, integral_id_gaussianReal] at h
  rw [gaussianReal_apply_eq_integral _ (hka_nn ht), Real.coe_toNNReal t ht.le] at h
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  simp_rw [abs_sub_comm x]
  exact h2

private lemma hka_bint {g : ℝ → ℝ} (hg : Measurable g) (hgm : ∀ y, |g y| ≤ 1) (r x : ℝ) :
    Integrable (fun y => heatKernel r (x - y) * g y) := by
  refine (hk_integrable r x).mul_bdd (c := 1) hg.aestronglyMeasurable ?_
  exact ae_of_all _ hgm

/-- `ha` facts -/
private theorem ha_mem {r : ℝ} (hr : 0 ≤ r) {g : ℝ → ℝ} (hg : Measurable g)
    (hgm : ∀ y, g y ∈ Icc (0 : ℝ) 1) (x : ℝ) : ha r g x ∈ Icc (0 : ℝ) 1 := by
  unfold ha
  split_ifs with h0
  · exact hgm x
  have hr0 : 0 < r := lt_of_le_of_ne hr (Ne.symm h0)
  refine ⟨integral_nonneg fun y => mul_nonneg (hk_nonneg _ _) (hgm y).1, ?_⟩
  rw [← hk_integral hr0 x]
  refine integral_mono (hka_bint hg (fun y => abs_le.2 ⟨by linarith [(hgm y).1], (hgm y).2⟩) r x)
    (hk_integrable r x) fun y => ?_
  exact mul_le_of_le_one_right (hk_nonneg _ _) (hgm y).2

private theorem ha_comp {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) {g : ℝ → ℝ} (hg : Measurable g)
    (hgm : ∀ y, |g y| ≤ 1) (x : ℝ) : ha r (ha s g) x = ha (r + s) g x := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [ha]
  rcases hs.eq_or_lt with rfl | hs
  · have : ha 0 g = g := by ext y; simp [ha]
    rw [this, add_zero]
  have hrs : 0 < r + s := by positivity
  simp only [ha, hr.ne', hs.ne', hrs.ne', ite_false]
  have hm : Measurable (fun p : ℝ × ℝ =>
      heatKernel r (x - p.1) * (heatKernel s (p.1 - p.2) * g p.2)) := by
    have h1 : Measurable fun p : ℝ × ℝ => heatKernel r (x - p.1) :=
      (hk_cont r).measurable.comp (by fun_prop)
    have h2 : Measurable fun p : ℝ × ℝ => heatKernel s (p.1 - p.2) :=
      (hk_cont s).measurable.comp (by fun_prop)
    exact h1.mul (h2.mul (hg.comp measurable_snd))
  have hms : AEStronglyMeasurable (fun p : ℝ × ℝ =>
      heatKernel r (x - p.1) * (heatKernel s (p.1 - p.2) * g p.2)) (volume.prod volume) :=
    hm.aestronglyMeasurable
  have hi : ∀ y, Integrable (fun z => heatKernel r (x - y) * (heatKernel s (y - z) * g z)) :=
    fun y => (hka_bint hg hgm s y).const_mul _
  have hint : Integrable (fun p : ℝ × ℝ =>
      heatKernel r (x - p.1) * (heatKernel s (p.1 - p.2) * g p.2)) (volume.prod volume) := by
    refine (integrable_prod_iff hms).2
      ⟨ae_of_all _ hi, ?_⟩
    refine (hk_integrable r x).mono'
      hms.norm.integral_prod_right' (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc _ ≤ ∫ z, heatKernel r (x - y) * heatKernel s (y - z) := by
          refine integral_mono (hi y).norm
            ((hk_integrable s y).const_mul _) fun z => ?_
          have h1 := hk_nonneg r (x - y)
          have h2 := hk_nonneg s (y - z)
          simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h2 (hgm z)) h1
      _ = _ := by rw [integral_const_mul, hk_integral hs, mul_one]
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [← mul_assoc]
  rw [integral_mul_const, hk_conv hr hs]

private lemma hka_subst {r : ℝ} (hr : 0 ≤ r) (g : ℝ → ℝ) (x : ℝ) :
    ha r g x = ∫ z, heatKernel 1 (0 - z) * g (x - Real.sqrt r * z) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [ha, ite_true, Real.sqrt_zero, zero_mul, sub_zero]
    rw [integral_mul_const, hk_integral one_pos, one_mul]
  have hq : 0 < Real.sqrt r := by positivity
  have h1 : ∀ z, heatKernel 1 (0 - z) = Real.sqrt r * heatKernel r (Real.sqrt r * z) := by
    intro z
    rw [hka_pos_eq one_pos, hka_pos_eq hr, mul_pow, Real.sq_sqrt hr.le, mul_one,
      Real.sqrt_mul (by positivity) r]
    have : -(0 - z) ^ 2 / 2 = -(r * z ^ 2) / (2 * r) := by field_simp; ring
    rw [this]
    field_simp
  simp only [ha, hr.ne', ite_false]
  simp_rw [h1, mul_assoc]
  rw [integral_const_mul,
    Measure.integral_comp_mul_left (fun w => heatKernel r w * g (x - w)) (Real.sqrt r),
    abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul,
    ← integral_sub_left_eq_self (fun w => heatKernel r w * g (x - w)) volume x]
  simp

private lemma hka_dom {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {G : α → ℝ → ℝ} (hG : Continuous fun p : α × ℝ => G p.1 p.2) (hb : ∀ a z, |G a z| ≤ 1) :
    Continuous fun a => ∫ z, heatKernel 1 (0 - z) * G a z := by
  refine continuous_of_dominated (bound := fun z => heatKernel 1 (0 - z)) (fun a => ?_)
    (fun a => ae_of_all _ fun z => ?_) (hk_integrable 1 0) (ae_of_all _ fun z => ?_)
  · have : Continuous (G a) := hG.comp (by fun_prop : Continuous fun z : ℝ => (a, z))
    exact (((hk_cont 1).comp (by fun_prop)).mul this).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (hk_nonneg _ _)]
    exact mul_le_of_le_one_right (hk_nonneg _ _) (hb a z)
  · exact continuous_const.mul (hG.comp (by fun_prop : Continuous fun a : α => (a, z)))

private theorem ha_cont {f : ℝ → ℝ} (hf : Continuous f) (hfm : ∀ y, f y ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun p : ℝ × ℝ => ha p.1 f p.2) (Ici 0 ×ˢ univ) := by
  have h : Continuous fun p : ℝ × ℝ =>
      ∫ z, heatKernel 1 (0 - z) * f (p.2 - Real.sqrt p.1 * z) :=
    hka_dom (G := fun p : ℝ × ℝ => fun z => f (p.2 - Real.sqrt p.1 * z)) (by fun_prop)
      fun p z => abs_le.2 ⟨by linarith [(hfm (p.2 - Real.sqrt p.1 * z)).1], (hfm _).2⟩
  exact h.continuousOn.congr fun p hp => hka_subst hp.1 f p.2

/-- continuity of the averaged field in time, up to the terminal time -/
private theorem ha_field_cont {g : ℝ≥0 → ℝ → ℝ} (hg : Continuous fun p : ℝ≥0 × ℝ => g p.1 p.2)
    (hgm : ∀ s y, g s y ∈ Icc (0 : ℝ) 1) (T x : ℝ) :
    ContinuousOn (fun s : ℝ≥0 => ha (T - s) (g s) x) {s | (s : ℝ) ≤ T} := by
  have h : Continuous fun s : ℝ≥0 =>
      ∫ z, heatKernel 1 (0 - z) * g s (x - Real.sqrt (T - s) * z) :=
    hka_dom (G := fun s : ℝ≥0 => fun z => g s (x - Real.sqrt (T - s) * z))
      (hg.comp (by fun_prop : Continuous fun p : ℝ≥0 × ℝ =>
        (p.1, x - Real.sqrt (T - p.1) * p.2)))
      fun s z => abs_le.2 ⟨by linarith [(hgm s (x - Real.sqrt (T - s) * z)).1], (hgm _ _).2⟩
  exact h.continuousOn.congr fun s hs => hka_subst (sub_nonneg.2 hs) (g s) x

/-! ### The heat semigroup on configurations -/

private lemma hkb_int_prod {n : ℕ} (r : ℝ) (x : Fin n → ℝ) :
    Integrable (fun w : Fin n → ℝ => ∏ i, heatKernel r (x i - w i)) :=
  Integrable.fintype_prod (f := fun i y => heatKernel r (x i - y)) fun i => hk_integrable r (x i)
private lemma hkb_integral_prod {n : ℕ} {r : ℝ} (hr : 0 < r) (x : Fin n → ℝ) :
    ∫ w : Fin n → ℝ, ∏ i, heatKernel r (x i - w i) = 1 := by
  have h := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ)
    (f := fun (i : Fin n) (y : ℝ) => heatKernel r (x i - y))
  rw [h]
  simp [hk_integral hr]
private lemma hkb_zero (x : ℝ) : heatKernel 0 x = 0 := by simp [heatKernel]
private lemma hkb_integral_prod_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (x : Fin n → ℝ) :
    ∫ w : Fin n → ℝ, ∏ i, heatKernel r (x i - w i) ≤ 1 := by
  rcases hr.eq_or_lt with rfl | hr
  · have h := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ)
      (f := fun (i : Fin n) (y : ℝ) => heatKernel 0 (x i - y))
    rw [h]
    refine Finset.prod_le_one₀ (fun i _ => ?_) (fun i _ => ?_) <;> simp [hkb_zero]
  · exact (hkb_integral_prod hr x).le
private lemma hkb_prod_nonneg {n : ℕ} (r : ℝ) (x w : Fin n → ℝ) :
    0 ≤ ∏ i, heatKernel r (x i - w i) := Finset.prod_nonneg fun _ _ => hk_nonneg _ _
private lemma hkb_int {n : ℕ} (r : ℝ) {ψ : (Fin n → ℝ) → ℝ} (hψ : Measurable ψ) {C : ℝ}
    (hC : ∀ w, |ψ w| ≤ C) (x : Fin n → ℝ) :
    Integrable (fun w : Fin n → ℝ => (∏ i, heatKernel r (x i - w i)) * ψ w) :=
  (hkb_int_prod r x).mul_bdd hψ.aestronglyMeasurable (Eventually.of_forall hC)

private theorem PP_const {n : ℕ} {r : ℝ} (hr : 0 < r) (c : ℝ) (x : Fin n → ℝ) :
    PP r (fun _ => c) x = c := by
  unfold PP
  rw [integral_mul_const, hkb_integral_prod hr, one_mul]
private theorem PP_integrable {n : ℕ} {r : ℝ} (hr : 0 < r) {ψ : (Fin n → ℝ) → ℝ}
    (hψ : Measurable ψ) {C : ℝ} (hC : ∀ w, |ψ w| ≤ C) (x : Fin n → ℝ) :
    Integrable (fun w : Fin n → ℝ => (∏ i, heatKernel r (x i - w i)) * ψ w) :=
  have _ := hr
  hkb_int r hψ hC x
private theorem PP_mono {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {ψ φ : (Fin n → ℝ) → ℝ} (hψ : Measurable ψ)
    (hφ : Measurable φ) {C : ℝ} (hC : ∀ w, |ψ w| ≤ C) (hC' : ∀ w, |φ w| ≤ C) (h : ∀ w, ψ w ≤ φ w)
    (x : Fin n → ℝ) : PP r ψ x ≤ PP r φ x :=
  have _ := hr
  integral_mono (hkb_int r hψ hC x) (hkb_int r hφ hC' x)
    fun w => mul_le_mul_of_nonneg_left (h w) (hkb_prod_nonneg r x w)
private theorem PP_abs_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {ψ : (Fin n → ℝ) → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ w, |ψ w| ≤ C) (x : Fin n → ℝ) : |PP r ψ x| ≤ C := by
  have h := norm_integral_le_of_norm_le ((hkb_int_prod r x).mul_const C)
    (f := fun w => (∏ i, heatKernel r (x i - w i)) * ψ w) (Eventually.of_forall fun w => by
      rw [norm_mul, Real.norm_of_nonneg (hkb_prod_nonneg r x w)]
      exact mul_le_mul_of_nonneg_left (hC w) (hkb_prod_nonneg r x w))
  rw [integral_mul_const] at h
  exact h.trans (mul_le_of_le_one_left hC0 (hkb_integral_prod_le hr x))
private lemma hkb_hk {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun a => heatKernel (f a) (g a) := hk_meas.comp (hf.prodMk hg)
private theorem PP_meas {n : ℕ} {φ : ℝ → (Fin n → ℝ) → ℝ}
    (hφ : Measurable fun p : ℝ × (Fin n → ℝ) => φ p.1 p.2) :
    Measurable (fun p : ℝ × ℝ × (Fin n → ℝ) => PP p.1 (φ p.2.1) p.2.2) := by
  have h : Measurable fun q : (ℝ × ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
      (∏ i, heatKernel q.1.1 (q.1.2.2 i - q.2 i)) * φ q.1.2.1 q.2 := by
    refine (Finset.measurable_prod _ fun i _ => hkb_hk (by fun_prop) (by fun_prop)).mul ?_
    exact hφ.comp (f := fun q : (ℝ × ℝ × (Fin n → ℝ)) × (Fin n → ℝ) => (q.1.2.1, q.2))
      (by fun_prop)
  exact h.stronglyMeasurable.integral_prod_right'.measurable
private lemma hkb_conv {n : ℕ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x z : Fin n → ℝ) :
    ∫ w : Fin n → ℝ, (∏ i, heatKernel r (x i - w i)) * ∏ i, heatKernel s (w i - z i) =
      ∏ i, heatKernel (r + s) (x i - z i) := by
  simp_rw [← Finset.prod_mul_distrib]
  have h := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ)
    (f := fun (i : Fin n) (y : ℝ) => heatKernel r (x i - y) * heatKernel s (y - z i))
  rw [h]
  simp_rw [hk_conv hr hs]
private lemma hkb_fub_meas {n : ℕ} (r s : ℝ) {ψ : (Fin n → ℝ) → ℝ} (hψ : Measurable ψ)
    (x : Fin n → ℝ) : Measurable fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
      (∏ i, heatKernel r (x i - q.1 i)) * ((∏ i, heatKernel s (q.1 i - q.2 i)) * ψ q.2) := by
  have h1 : Measurable fun q : (Fin n → ℝ) × (Fin n → ℝ) => ∏ i, heatKernel r (x i - q.1 i) :=
    Finset.measurable_prod _ fun i _ => hkb_hk measurable_const (by fun_prop)
  have h2 : Measurable fun q : (Fin n → ℝ) × (Fin n → ℝ) => ∏ i, heatKernel s (q.1 i - q.2 i) :=
    Finset.measurable_prod _ fun i _ => hkb_hk measurable_const (by fun_prop)
  exact h1.mul (h2.mul (hψ.comp measurable_snd))
private lemma hkb_PP_meas {n : ℕ} (s : ℝ) {ψ : (Fin n → ℝ) → ℝ} (hψ : Measurable ψ) :
    Measurable (PP s ψ) :=
  (PP_meas (φ := fun _ => ψ) (hψ.comp measurable_snd)).comp
    (f := fun w : Fin n → ℝ => (s, (0 : ℝ), w)) (by fun_prop)
private lemma hkb_fub {n : ℕ} {r s : ℝ} (hs : 0 < s) {ψ : (Fin n → ℝ) → ℝ}
    (hψ : Measurable ψ) {C : ℝ} (hC : ∀ w, |ψ w| ≤ C) (x : Fin n → ℝ) :
    Integrable (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
      (∏ i, heatKernel r (x i - q.1 i)) * ((∏ i, heatKernel s (q.1 i - q.2 i)) * ψ q.2))
      (volume.prod volume) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rw [integrable_prod_iff (hkb_fub_meas r s hψ x).aestronglyMeasurable]
  constructor
  · refine Eventually.of_forall fun w => ?_
    simp only
    exact (hkb_int s hψ hC w).const_mul _
  · have hb : ∀ w, |PP s (fun z => |ψ z|) w| ≤ C :=
      PP_abs_le hs.le hC0 fun w => (abs_abs _).trans_le (hC w)
    have h := hkb_int r (hkb_PP_meas s hψ.abs) hb x
    simp only [norm_mul, Real.norm_of_nonneg (hkb_prod_nonneg _ _ _), integral_const_mul,
      Real.norm_eq_abs]
    exact h
private theorem PP_comp {n : ℕ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {ψ : (Fin n → ℝ) → ℝ}
    (hψ : Measurable ψ) {C : ℝ} (hC : ∀ w, |ψ w| ≤ C) (x : Fin n → ℝ) :
    PP r (PP s ψ) x = PP (r + s) ψ x := by
  unfold PP
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (hkb_fub hs hψ hC x)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [← mul_assoc]
  rw [integral_mul_const, hkb_conv hr hs]

private lemma hkb_time {n : ℕ} {φ : ℝ → (Fin n → ℝ) → ℝ}
    (hφ : Measurable fun p : ℝ × (Fin n → ℝ) => φ p.1 p.2) (t : ℝ) (x : Fin n → ℝ) :
    Measurable fun s => PP (t - s) (φ s) x :=
  (PP_meas hφ).comp (f := fun s : ℝ => (t - s, s, x)) (by fun_prop)
private theorem PP_src_intble {n : ℕ} {φ : ℝ → (Fin n → ℝ) → ℝ}
    (hφ : Measurable fun p : ℝ × (Fin n → ℝ) => φ p.1 p.2) {C : ℝ} (hC : ∀ s w, |φ s w| ≤ C)
    (t : ℝ) (ht : 0 ≤ t) (x : Fin n → ℝ) :
    IntervalIntegrable (fun s => PP (t - s) (φ s) x) volume 0 t := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  refine (intervalIntegrable_const (c := C)).mono_fun (hkb_time hφ t x).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun s hs => ?_)
  rw [uIoc_of_le ht] at hs
  exact (PP_abs_le (sub_nonneg.2 hs.2) hC0 (hC s) x).trans (le_abs_self C)
private theorem PP_col_intble {n : ℕ} {φ : ℝ → (Fin n → ℝ) → ℝ}
    (hφ : Measurable fun p : ℝ × (Fin n → ℝ) => φ p.1 p.2) {C : ℝ} (hC : ∀ s w, |φ s w| ≤ C)
    (t : ℝ) (ht : 0 ≤ t) (x : Fin n → ℝ) (i j : Fin n) :
    IntervalIntegrable (fun s => PP (t - s) (fun w => heatKernel (t - s) (x j - w i) * φ s w) x)
      volume 0 t := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have h1 : IntervalIntegrable (fun s : ℝ => C * (t - s) ^ (-(1 / 2) : ℝ)) volume 0 t := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
      (r := -(1 / 2)) (by norm_num)).comp_sub_left t
    simpa using (h.symm.const_mul C)
  refine h1.mono_fun (hkb_time (φ := fun s w => heatKernel (t - s) (x j - w i) * φ s w)
    ((hkb_hk (by fun_prop) (by fun_prop)).mul hφ) t x).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun s hs => ?_)
  rw [uIoc_of_le ht] at hs
  have hn : 0 ≤ C * (t - s) ^ (-(1 / 2) : ℝ) :=
    mul_nonneg hC0 (Real.rpow_nonneg (sub_nonneg.2 hs.2) _)
  simp only
  rw [Real.norm_of_nonneg hn]
  refine PP_abs_le (sub_nonneg.2 hs.2) hn (fun w => ?_) x
  rw [abs_mul, abs_of_nonneg (hk_nonneg _ _), mul_comm]
  refine mul_le_mul (hC s w) ?_ (hk_nonneg _ _) hC0
  rcases (sub_nonneg.2 hs.2).eq_or_lt with h | h
  · rw [← h, hkb_zero]
    exact Real.rpow_nonneg le_rfl _
  · refine (hk_le_one_div_sqrt h _).trans_eq ?_
    rw [Real.rpow_neg h.le, Real.sqrt_eq_rpow, one_div]

private theorem ce_eq_cf {n : ℕ} (j : Fin (n + 1)) (w : Fin (n + 1) → ℝ) :
    ce w j = cf (w ∘ j.succAbove) := by
  have h : (Finset.univ.erase j) = Finset.univ.map (Fin.succAboveEmb j) := by
    rw [Fin.univ_succAbove n j, Finset.erase_cons]
  rw [ce, h, Finset.map_val, Multiset.map_map]
  rfl
private theorem cf_eq_cons {n : ℕ} (w : Fin n → ℝ) (j : Fin n) : cf w = w j ::ₘ ce w j := by
  rw [ce, ← Multiset.map_cons, Finset.erase_val, Multiset.cons_erase (Finset.mem_univ_val j), cf]
private theorem ce_update {n : ℕ} (w : Fin n → ℝ) (j : Fin n) (c : ℝ) :
    ce (Function.update w j c) j = ce w j :=
  Multiset.map_congr rfl fun _ hi =>
    Function.update_of_ne (Finset.mem_erase.1 (Finset.mem_def.2 hi)).1 _ _
private lemma hkb_exists {α : Type*} (L : Multiset α) (m : ℕ) (hm : m = L.card) :
    ∃ x : Fin m → α, Finset.univ.val.map x = L := by
  subst hm
  obtain ⟨l, rfl⟩ := Quot.exists_rep L
  exact ⟨l.get, (Fin.univ_val_map l.get).trans (congrArg _ (List.ofFn_get l))⟩
private theorem exists_cf (L : Multiset ℝ) : ∃ x : Fin L.card → ℝ, cf x = L := hkb_exists L _ rfl
private theorem cf_card {n : ℕ} (w : Fin n → ℝ) : (cf w).card = n := by simp [cf]
private theorem ce_card {n : ℕ} (w : Fin n → ℝ) (j : Fin n) : (ce w j).card = n - 1 := by
  rw [ce, Multiset.card_map, Finset.card_val, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin]
private theorem rep_ce_eq {n : ℕ} (i : Fin n) (k : ℕ) :
    ∃ (m : ℕ) (φ : Fin m → Fin n), m = k + (n - 1) ∧
    ∀ w : Fin n → ℝ, Multiset.replicate k (w i) + ce w i = cf (w ∘ φ) := by
  obtain ⟨φ, h⟩ := hkb_exists (Multiset.replicate k i + (Finset.univ.erase i).val) (k + (n - 1))
    (by rw [Multiset.card_add, Multiset.card_replicate, Finset.card_val,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin])
  refine ⟨_, φ, rfl, fun w => ?_⟩
  rw [cf, ← Multiset.map_map, h, Multiset.map_add, Multiset.map_replicate, ce]
private theorem mom_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ} (hG : Measurable G) {u : ℝ≥0 → ℝ → Ω → ℝ}
    (hu : Measurable (fun p : (ℝ≥0 × ℝ) × Ω => u p.1.1 p.1.2 p.2)) (n : ℕ) :
    Measurable (fun p : ℝ≥0 × (Fin n → ℝ) => mom P G u p.1 (cf p.2)) := by
  have h : Measurable fun q : (ℝ≥0 × (Fin n → ℝ)) × Ω => G q.2 * ∏ i, u q.1.1 (q.1.2 i) q.2 := by
    refine (hG.comp measurable_snd).mul (Finset.measurable_prod _ fun i _ => ?_)
    exact hu.comp (by fun_prop :
      Measurable fun q : (ℝ≥0 × (Fin n → ℝ)) × Ω => ((q.1.1, q.1.2 i), q.2))
  have h2 := h.stronglyMeasurable.integral_prod_right' (ν := P)
  simp only [mom, cf, Multiset.map_map]
  exact h2.measurable
private theorem field_meas {Ω : Type*} [MeasurableSpace Ω] {u : ℝ≥0 → ℝ → Ω → ℝ}
    (hm : ∀ t x, Measurable (u t x)) (hc : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => u p.1 p.2 ω) :
    Measurable (fun p : (ℝ≥0 × ℝ) × Ω => u p.1.1 p.1.2 p.2) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun (p : ℝ≥0 × ℝ) ω => u p.1 p.2 ω) hc
    fun p => hm p.1 p.2

/-! ### Walsh integrals of elementary integrands -/

section WALE
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : Set (ℝ × ℝ) → Ω → ℝ}

/-- the `j`-th rectangle -/
private def wale_R (E : WalshElementary F) (j : Fin E.n) : Set (ℝ × ℝ) :=
  Ioc (E.start j : ℝ) (E.stop j : ℝ) ×ˢ E.spatial j

private lemma wale_adm (E : WalshElementary F) (j : Fin E.n) : IsAdmissible (wale_R E j) := by
  refine ⟨measurableSet_Ioc.prod (E.spatialMeas j), ?_⟩
  rw [wale_R, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top (by simp) (E.spatialFin j)

private lemma wale_sub (E : WalshElementary F) (j : Fin E.n) :
    wale_R E j ⊆ Ioi (E.start j : ℝ) ×ˢ univ :=
  prod_mono Ioc_subset_Ioi_self (subset_univ _)

private lemma wale_adm_of {A B : Set (ℝ × ℝ)} (hA : IsAdmissible A) (hB : MeasurableSet B)
    (h : B ⊆ A) : IsAdmissible B :=
  ⟨hB, (measure_mono h).trans_lt hA.2⟩

private lemma wale_union {A B : Set (ℝ × ℝ)} (hA : IsAdmissible A) (hB : IsAdmissible B) :
    IsAdmissible (A ∪ B) :=
  ⟨hA.1.union hB.1, measure_union_lt_top hA.2 hB.2⟩

private lemma wale_ia {f g : Ω → ℝ} {a b : ℝ} (hf : Integrable f P ∧ ∫ ω, f ω ∂P = a)
    (hg : Integrable g P ∧ ∫ ω, g ω ∂P = b) :
    Integrable (fun ω => f ω + g ω) P ∧ ∫ ω, f ω + g ω ∂P = a + b :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

private lemma wale_is {f g : Ω → ℝ} {a b : ℝ} (hf : Integrable f P ∧ ∫ ω, f ω ∂P = a)
    (hg : Integrable g P ∧ ∫ ω, g ω ∂P = b) :
    Integrable (fun ω => f ω - g ω) P ∧ ∫ ω, f ω - g ω ∂P = a - b :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

private lemma wale_ic (c : ℝ) {f : Ω → ℝ} {a : ℝ} (hf : Integrable f P ∧ ∫ ω, f ω ∂P = a) :
    Integrable (fun ω => c * f ω) P ∧ ∫ ω, c * f ω ∂P = c * a :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2]⟩

/-- a.s. additivity on disjoint sets -/
private lemma wale_add (hW : IsWhiteNoise F P W) {A B : Set (ℝ × ℝ)} (hA : IsAdmissible A)
    (hB : IsAdmissible B) (hd : Disjoint A B) : W (A ∪ B) =ᵐ[P] fun ω => W A ω + W B ω := by
  have hc := hW.2.2.2.2.1
  have hU := wale_union hA hB
  have i1 := hc _ _ hU hU
  have i2 := hc _ _ hU hA
  have i3 := hc _ _ hU hB
  have i4 := hc _ _ hA hA
  have i5 := hc _ _ hB hB
  have i6 := hc _ _ hA hB
  have e2 : (A ∪ B) ∩ A = A := by simp
  have e3 : (A ∪ B) ∩ B = B := by simp
  have hvol : (volume (A ∪ B)).toReal = (volume A).toReal + (volume B).toReal := by
    rw [measure_union hd hB.1, ENNReal.toReal_add hA.2.ne hB.2.ne]
  rw [inter_self, hvol] at i1
  rw [e2] at i2
  rw [e3] at i3
  rw [inter_self] at i4 i5
  rw [hd.inter_eq, measure_empty, ENNReal.toReal_zero] at i6
  have hI := wale_ia (wale_is (wale_is (wale_ia (wale_ia i1 i4) i5) (wale_ic 2 i2)) (wale_ic 2 i3))
    (wale_ic 2 i6)
  have hfun : (fun ω => (W (A ∪ B) ω - (W A ω + W B ω)) ^ 2) =
      fun ω => W (A ∪ B) ω * W (A ∪ B) ω + W A ω * W A ω + W B ω * W B ω
        - 2 * (W (A ∪ B) ω * W A ω) - 2 * (W (A ∪ B) ω * W B ω) + 2 * (W A ω * W B ω) := by
    funext ω; ring
  rw [← hfun] at hI
  obtain ⟨hint, h0⟩ := hI
  replace h0 := h0.trans (b := _) (c := 0) (by ring)
  have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hint).1 h0
  filter_upwards [this] with ω hω
  have h1 : (W (A ∪ B) ω - (W A ω + W B ω)) ^ 2 = 0 := hω
  have h2 := pow_eq_zero_iff (two_ne_zero) |>.1 h1
  linarith

private lemma wale_int {c X : Ω → ℝ} (hc : Measurable c) {C : ℝ} (hC : ∀ ω, |c ω| ≤ C)
    (hX : Integrable X P) : Integrable (fun ω => c ω * X ω) P :=
  hX.bdd_mul hc.aestronglyMeasurable (Eventually.of_forall hC)

private lemma wale_indep (hW : IsWhiteNoise F P W) {t : ℝ≥0} {A : Set (ℝ × ℝ)}
    (hA : IsAdmissible A) (hAt : A ⊆ Ioi (t : ℝ) ×ˢ univ) {c : Ω → ℝ} (hc : Measurable[F t] c) :
    IndepFun c (W A) P := by
  rw [IndepFun_iff_Indep]
  exact (indep_of_indep_of_le_right (hW.2.2.2.2.2.2 t A hA hAt) hc.comap_le).symm

private lemma wale_zero (hW : IsWhiteNoise F P W) {t : ℝ≥0} {A : Set (ℝ × ℝ)}
    (hA : IsAdmissible A) (hAt : A ⊆ Ioi (t : ℝ) ×ˢ univ) {c : Ω → ℝ} (hc : Measurable[F t] c) :
    ∫ ω, c ω * W A ω ∂P = 0 := by
  rw [(wale_indep hW hA hAt hc).integral_fun_mul_eq_mul_integral
    (hc.mono (F.le t) le_rfl).aestronglyMeasurable (hW.1 A hA).aestronglyMeasurable,
    hW.2.2.2.1 A hA, mul_zero]

private lemma wale_sq (hW : IsWhiteNoise F P W) {t : ℝ≥0} {A : Set (ℝ × ℝ)}
    (hA : IsAdmissible A) (hAt : A ⊆ Ioi (t : ℝ) ×ˢ univ) {c : Ω → ℝ} (hc : Measurable[F t] c) :
    ∫ ω, c ω * (W A ω * W A ω) ∂P = (∫ ω, c ω ∂P) * (volume A).toReal := by
  have h := (wale_indep hW hA hAt hc).comp (measurable_id) (measurable_id.mul measurable_id)
  have h2 : IndepFun c (fun ω => W A ω * W A ω) P := h
  rw [h2.integral_fun_mul_eq_mul_integral (hc.mono (F.le t) le_rfl).aestronglyMeasurable
    ((hW.1 A hA).mul (hW.1 A hA)).aestronglyMeasurable, (hW.2.2.2.2.1 A A hA hA).2, inter_self]

/-- disjoint sets after time `t` -/
private lemma wale_disj (hW : IsWhiteNoise F P W) {t : ℝ≥0} {A B : Set (ℝ × ℝ)}
    (hA : IsAdmissible A) (hAt : A ⊆ Ioi (t : ℝ) ×ˢ univ) (hB : IsAdmissible B)
    (hBt : B ⊆ Ioi (t : ℝ) ×ˢ univ) (hd : Disjoint A B) {c : Ω → ℝ} (hc : Measurable[F t] c)
    {C : ℝ} (hC : ∀ ω, |c ω| ≤ C) : ∫ ω, c ω * (W A ω * W B ω) ∂P = 0 := by
  have hc' := hc.mono (F.le t) le_rfl
  have hcov := hW.2.2.2.2.1
  have hU := wale_union hA hB
  have j1 := wale_int hc' hC (hcov _ _ hU hU).1
  have j2 := wale_int hc' hC (hcov _ _ hA hA).1
  have j3 := wale_int hc' hC (hcov _ _ hB hB).1
  have e : (fun ω => c ω * (W A ω * W B ω)) =ᵐ[P] fun ω => 1 / 2 *
      (c ω * (W (A ∪ B) ω * W (A ∪ B) ω) - c ω * (W A ω * W A ω) - c ω * (W B ω * W B ω)) := by
    filter_upwards [wale_add hW hA hB hd] with ω hω
    rw [hω]; ring
  have := wale_is (wale_is ⟨j1, wale_sq hW hU (union_subset hAt hBt) hc⟩ ⟨j2, wale_sq hW hA hAt hc⟩)
    ⟨j3, wale_sq hW hB hBt hc⟩
  rw [integral_congr_ae e, integral_const_mul, this.2, measure_union hd hB.1,
    ENNReal.toReal_add hA.2.ne hB.2.ne]
  ring

/-- both sets after time `t` -/
private lemma wale_after (hW : IsWhiteNoise F P W) {t : ℝ≥0} {A B : Set (ℝ × ℝ)}
    (hA : IsAdmissible A) (hAt : A ⊆ Ioi (t : ℝ) ×ˢ univ) (hB : IsAdmissible B)
    (hBt : B ⊆ Ioi (t : ℝ) ×ˢ univ) {c : Ω → ℝ} (hc : Measurable[F t] c)
    {C : ℝ} (hC : ∀ ω, |c ω| ≤ C) :
    ∫ ω, c ω * (W A ω * W B ω) ∂P = (∫ ω, c ω ∂P) * (volume (A ∩ B)).toReal := by
  have hc' := hc.mono (F.le t) le_rfl
  have hcov := hW.2.2.2.2.1
  have hX := wale_adm_of hA (hA.1.diff hB.1) sdiff_subset
  have hY := wale_adm_of hB (hB.1.diff hA.1) sdiff_subset
  have hZ := wale_adm_of hA (hA.1.inter hB.1) inter_subset_left
  have dXY : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have dXZ : Disjoint (A \ B) (A ∩ B) := disjoint_sdiff_inter
  have dYZ : Disjoint (B \ A) (A ∩ B) := by rw [inter_comm]; exact disjoint_sdiff_inter
  have a1 := wale_add hW hX hZ dXZ
  have a2 := wale_add hW hY hZ dYZ
  rw [sdiff_union_inter] at a1
  rw [inter_comm, sdiff_union_inter, inter_comm] at a2
  have j1 := wale_int hc' hC (hcov _ _ hX hY).1
  have j2 := wale_int hc' hC (hcov _ _ hX hZ).1
  have j3 := wale_int hc' hC (hcov _ _ hY hZ).1
  have j4 := wale_int hc' hC (hcov _ _ hZ hZ).1
  have e : (fun ω => c ω * (W A ω * W B ω)) =ᵐ[P] fun ω =>
      c ω * (W (A \ B) ω * W (B \ A) ω) + c ω * (W (A \ B) ω * W (A ∩ B) ω)
        + c ω * (W (B \ A) ω * W (A ∩ B) ω) + c ω * (W (A ∩ B) ω * W (A ∩ B) ω) := by
    filter_upwards [a1, a2] with ω h1 h2
    rw [h1, h2]; ring
  have sX : A \ B ⊆ _ := sdiff_subset.trans hAt
  have sY : B \ A ⊆ _ := sdiff_subset.trans hBt
  have sZ : A ∩ B ⊆ _ := inter_subset_left.trans hAt
  have := wale_ia (wale_ia (wale_ia ⟨j1, wale_disj hW hX sX hY sY dXY hc hC⟩
    ⟨j2, wale_disj hW hX sX hZ sZ dXZ hc hC⟩) ⟨j3, wale_disj hW hY sY hZ sZ dYZ hc hC⟩)
    ⟨j4, wale_sq hW hZ sZ hc⟩
  rw [integral_congr_ae e, this.2]
  ring

/-- one set after time `t`, the other arbitrary -/
private lemma wale_half (hW : IsWhiteNoise F P W) {t : ℝ≥0} {A B : Set (ℝ × ℝ)}
    (hA : IsAdmissible A) (hB : IsAdmissible B)
    (hBt : B ⊆ Ioi (t : ℝ) ×ˢ univ) {c : Ω → ℝ} (hc : Measurable[F t] c)
    {C : ℝ} (hC : ∀ ω, |c ω| ≤ C) :
    ∫ ω, c ω * (W A ω * W B ω) ∂P = (∫ ω, c ω ∂P) * (volume (A ∩ B)).toReal := by
  have hc' := hc.mono (F.le t) le_rfl
  have hcov := hW.2.2.2.2.1
  have hH : MeasurableSet (Ioi (t : ℝ) ×ˢ (univ : Set ℝ)) := measurableSet_Ioi.prod .univ
  have hX := wale_adm_of hA (hA.1.diff hH) sdiff_subset
  have hZ := wale_adm_of hA (hA.1.inter hH) inter_subset_left
  have a1 := wale_add hW hX hZ disjoint_sdiff_inter
  rw [sdiff_union_inter] at a1
  have j1 := wale_int hc' hC (hcov _ _ hX hB).1
  have j2 := wale_int hc' hC (hcov _ _ hZ hB).1
  have e : (fun ω => c ω * (W A ω * W B ω)) =ᵐ[P] fun ω =>
      c ω * (W (A \ Ioi (t : ℝ) ×ˢ univ) ω * W B ω) +
        c ω * (W (A ∩ Ioi (t : ℝ) ×ˢ univ) ω * W B ω) := by
    filter_upwards [a1] with ω h1
    rw [h1]; ring
  have sX : A \ Ioi (t : ℝ) ×ˢ univ ⊆ Iic (t : ℝ) ×ˢ univ := by
    intro p hp
    have h2 := hp.2
    simp only [mem_prod, mem_Ioi, mem_univ, and_true, not_lt] at h2
    exact ⟨h2, mem_univ _⟩
  have m1 : Measurable[F t] fun ω => c ω * W (A \ Ioi (t : ℝ) ×ˢ univ) ω :=
    hc.mul (hW.2.2.2.2.2.1 t _ hX sX).measurable
  have z1 : ∫ ω, c ω * (W (A \ Ioi (t : ℝ) ×ˢ univ) ω * W B ω) ∂P = 0 := by
    simpa only [mul_assoc] using wale_zero hW hB hBt m1
  have hs : A ∩ Ioi (t : ℝ) ×ˢ univ ∩ B = A ∩ B := by
    rw [inter_assoc, inter_eq_right.2 hBt]
  rw [integral_congr_ae e, integral_add j1 j2, z1, zero_add,
    wale_after hW hZ inter_subset_right hB hBt hc hC, hs]

private lemma wale_pair [IsProbabilityMeasure P] (hW : IsWhiteNoise F P W)
    (E E' : WalshElementary F) (s : ℝ≥0)
    (hs : ∀ j, s ≤ E.start j) {G : Ω → ℝ} (hG : Measurable[F s] G)
    (hGb : ∀ ω, |G ω| ≤ 1) (j : Fin E.n) (k : Fin E'.n) :
    ∫ ω, (G ω * (E.coeff j ω * E'.coeff k ω)) * (W (wale_R E j) ω * W (wale_R E' k) ω) ∂P =
      (∫ ω, G ω * (E.coeff j ω * E'.coeff k ω) ∂P) *
        (volume (wale_R E j ∩ wale_R E' k)).toReal := by
  obtain ⟨C, hC⟩ := E.coeffBdd j
  obtain ⟨C', hC'⟩ := E'.coeffBdd k
  have hb : ∀ ω, |G ω * (E.coeff j ω * E'.coeff k ω)| ≤ 1 * (C * C') := by
    intro ω
    rw [abs_mul, abs_mul]
    have h0 := (abs_nonneg _).trans (hC ω)
    exact mul_le_mul (hGb ω) (mul_le_mul (hC ω) (hC' ω) (abs_nonneg _) h0) (by positivity)
      zero_le_one
  have hm : ∀ t, E.start j ≤ t → E'.start k ≤ t →
      Measurable[F t] fun ω => G ω * (E.coeff j ω * E'.coeff k ω) := fun t h1 h2 =>
    (hG.mono (F.mono ((hs j).trans h1)) le_rfl).mul
      (((E.coeffMeas j).measurable.mono (F.mono h1) le_rfl).mul
        ((E'.coeffMeas k).measurable.mono (F.mono h2) le_rfl))
  rcases le_total (E.start j) (E'.start k) with h | h
  · exact wale_half hW (wale_adm E j) (wale_adm E' k) (wale_sub E' k) (hm _ h le_rfl) hb
  · have := wale_half hW (wale_adm E' k) (wale_adm E j) (wale_sub E j) (hm _ le_rfl h) hb
    rw [inter_comm, ← this]
    exact integral_congr_ae (Eventually.of_forall fun ω => by ring)

private lemma wale_cm (E : WalshElementary F) (j : Fin E.n) : Measurable (E.coeff j) :=
  (E.coeffMeas j).measurable.mono (F.le _) le_rfl

private lemma wale_ci [IsProbabilityMeasure P] (E E' : WalshElementary F) (j : Fin E.n)
    (k : Fin E'.n) : Integrable (fun ω => E.coeff j ω * E'.coeff k ω) P := by
  obtain ⟨C, hC⟩ := E.coeffBdd j
  obtain ⟨C', hC'⟩ := E'.coeffBdd k
  exact wale_int (wale_cm E j) hC
    (Integrable.of_bound (wale_cm E' k).aestronglyMeasurable C' (Eventually.of_forall hC'))

private lemma wale_ind (A B : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    A.indicator (fun _ => (1 : ℝ)) p * B.indicator (fun _ => 1) p =
      (A ∩ B).indicator (fun _ => 1) p := by
  by_cases h1 : p ∈ A <;> by_cases h2 : p ∈ B <;> simp [h1, h2]

private lemma wale_proc (E E' : WalshElementary F) (p : ℝ × ℝ) (ω : Ω) :
    E.toProcess p ω * E'.toProcess p ω = ∑ j, ∑ k, (E.coeff j ω * E'.coeff k ω) *
      (wale_R E j ∩ wale_R E' k).indicator (fun _ => 1) p := by
  simp only [WalshElementary.toProcess, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← wale_ind, wale_R, wale_R]; ring

private lemma wale_indi (E E' : WalshElementary F) (j : Fin E.n) (k : Fin E'.n) :
    Integrable ((wale_R E j ∩ wale_R E' k).indicator (fun _ => (1 : ℝ))) := by
  have h := wale_adm_of (wale_adm E j) ((wale_adm E j).1.inter (wale_adm E' k).1)
    inter_subset_left
  exact (integrable_indicator_iff h.1).2 (integrableOn_const h.2.ne)

private theorem elem_memLp [IsProbabilityMeasure P] (hW : IsWhiteNoise F P W)
    (E : WalshElementary F) : MemLp (E.integral W) 2 P := by
  refine memLp_finsetSum _ fun j _ => ?_
  obtain ⟨C, hC⟩ := E.coeffBdd j
  refine (hW.2.2.1 _ (wale_adm E j)).of_le_mul (c := C)
    ((wale_cm E j).mul (hW.1 _ (wale_adm E j))).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hC ω) (abs_nonneg _)

private theorem elem_mean [IsProbabilityMeasure P] (hW : IsWhiteNoise F P W) (E : WalshElementary F)
    (s : ℝ≥0) (hs : ∀ j, s ≤ E.start j) {G : Ω → ℝ} (hG : Measurable[F s] G)
    (hGb : ∀ ω, |G ω| ≤ 1) :
    ∫ ω, G ω * E.integral W ω ∂P = 0 := by
  have hG' := hG.mono (F.le s) le_rfl
  have e : (fun ω => G ω * E.integral W ω) =
      fun ω => ∑ j, G ω * (E.coeff j ω * W (wale_R E j) ω) := by
    funext ω; rw [← Finset.mul_sum]; rfl
  rw [e, integral_finsetSum]
  · refine Finset.sum_eq_zero fun j _ => ?_
    have m : Measurable[F (E.start j)] fun ω => G ω * E.coeff j ω :=
      (hG.mono (F.mono (hs j)) le_rfl).mul (E.coeffMeas j).measurable
    simpa only [mul_assoc] using wale_zero hW (wale_adm E j) (wale_sub E j) m
  · intro j _
    obtain ⟨C, hC⟩ := E.coeffBdd j
    exact wale_int hG' hGb (wale_int (wale_cm E j) hC
      ((hW.2.2.1 _ (wale_adm E j)).integrable one_le_two))

private theorem elem_cov [IsProbabilityMeasure P] (hW : IsWhiteNoise F P W)
    (E E' : WalshElementary F) (s : ℝ≥0)
    (hs : ∀ j, s ≤ E.start j) (hs' : ∀ j, s ≤ E'.start j) {G : Ω → ℝ} (hG : Measurable[F s] G)
    (hGb : ∀ ω, |G ω| ≤ 1) :
    ∫ ω, G ω * (E.integral W ω * E'.integral W ω) ∂P =
      ∫ p, ∫ ω, G ω * (E.toProcess p ω * E'.toProcess p ω) ∂P := by
  have _ := hs'
  have hG' := hG.mono (F.le s) le_rfl
  have hl : ∫ ω, G ω * (E.integral W ω * E'.integral W ω) ∂P = ∑ j : Fin E.n,
      ∑ k : Fin E'.n, (∫ ω, G ω * (E.coeff j ω * E'.coeff k ω) ∂P) *
        (volume (wale_R E j ∩ wale_R E' k)).toReal := by
    have e : (fun ω => G ω * (E.integral W ω * E'.integral W ω)) = fun ω => ∑ j, ∑ k,
        (G ω * (E.coeff j ω * E'.coeff k ω)) * (W (wale_R E j) ω * W (wale_R E' k) ω) := by
      funext ω
      simp only [WalshElementary.integral, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [wale_R, wale_R]; ring
    have hi : ∀ j k, Integrable (fun ω =>
        (G ω * (E.coeff j ω * E'.coeff k ω)) * (W (wale_R E j) ω * W (wale_R E' k) ω)) P := by
      intro j k
      obtain ⟨C, hC⟩ := E.coeffBdd j
      obtain ⟨C', hC'⟩ := E'.coeffBdd k
      have := wale_int hG' hGb (wale_int (wale_cm E j) hC (wale_int (wale_cm E' k) hC'
        (hW.2.2.2.2.1 _ _ (wale_adm E j) (wale_adm E' k)).1))
      simpa only [mul_assoc] using this
    rw [e, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi j k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hi j k]
    exact Finset.sum_congr rfl fun k _ => wale_pair hW E E' s hs hG hGb j k
  have hr : ∀ p, ∫ ω, G ω * (E.toProcess p ω * E'.toProcess p ω) ∂P = ∑ j, ∑ k,
      (∫ ω, G ω * (E.coeff j ω * E'.coeff k ω) ∂P) *
        (wale_R E j ∩ wale_R E' k).indicator (fun _ => 1) p := by
    intro p
    have hi : ∀ j k, Integrable (fun ω => (G ω * (E.coeff j ω * E'.coeff k ω)) *
        (wale_R E j ∩ wale_R E' k).indicator (fun _ => 1) p) P := fun j k =>
      (wale_int hG' hGb (wale_ci E E' j k)).mul_const _
    have e : (fun ω => G ω * (E.toProcess p ω * E'.toProcess p ω)) = fun ω => ∑ j, ∑ k,
        (G ω * (E.coeff j ω * E'.coeff k ω)) *
          (wale_R E j ∩ wale_R E' k).indicator (fun _ => 1) p := by
      funext ω
      simp only [wale_proc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
    rw [e, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi j k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hi j k]
    exact Finset.sum_congr rfl fun k _ => integral_mul_const _ _
  have hi : ∀ j k, Integrable (fun p => (∫ ω, G ω * (E.coeff j ω * E'.coeff k ω) ∂P) *
      (wale_R E j ∩ wale_R E' k).indicator (fun _ => 1) p) := fun j k =>
    (wale_indi E E' j k).const_mul _
  simp only [hr]
  rw [hl, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi j k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => hi j k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_indicator_const _ ((wale_adm E j).1.inter (wale_adm E' k).1)]
  simp [Measure.real]

private theorem elem_meas (E : WalshElementary F) :
    Measurable (fun p : (ℝ × ℝ) × Ω => E.toProcess p.1 p.2) := by
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((wale_cm E j).comp measurable_snd).mul
    ((measurable_const.indicator (wale_adm E j).1).comp measurable_fst)

private theorem elem_sq_integrable [IsProbabilityMeasure P] (E : WalshElementary F) :
    Integrable (fun p : (ℝ × ℝ) × Ω => E.toProcess p.1 p.2 ^ 2) (volume.prod P) := by
  simp only [sq, wale_proc]
  refine integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => ?_
  simpa only [mul_comm] using (wale_indi E E j k).mul_prod (wale_ci (P := P) E E j k)
end WALE

/-! ### Walsh integrals -/

section WALX

private lemma walx_sq {α : Type*} [MeasurableSpace α] (μ : Measure α) {g : α → ℝ}
    (hg : AEStronglyMeasurable g μ) : ∫⁻ a, ENNReal.ofReal (g a ^ 2) ∂μ = eLpNorm g 2 μ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := g) (p := 2) two_ne_zero hg
  have h2 : eLpNorm g 2 μ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by simpa using h
  rw [h2]
  refine lintegral_congr fun a => ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private lemma walx_sq0 {x : ℕ → ℝ≥0∞} :
    Tendsto (fun n => x n ^ 2) atTop (𝓝 0) ↔ Tendsto x atTop (𝓝 0) := by
  constructor
  · intro h
    have h1 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp h
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
    refine h1.congr fun n => ?_
    simp only [Function.comp]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  · intro h
    simpa using ENNReal.Tendsto.pow (n := 2) h

private lemma walx_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}
    {g : α → ℝ} (hf : ∀ n, MemLp (f n) 2 μ)
    (h : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0)) : MemLp g 2 μ := by
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have h1 : MemLp (f n - g) 2 μ := hn
  have h2 := (hf n).sub h1
  simpa using h2

private lemma walx_lim {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ)
    (h : Tendsto (fun n : ℕ × ℕ => eLpNorm (f n.1 - f n.2) 2 μ) atTop (𝓝 0)) :
    ∃ Z : α → ℝ, Measurable Z ∧ MemLp Z 2 μ ∧
      Tendsto (fun n => eLpNorm (f n - Z) 2 μ) atTop (𝓝 0) := by
  have hc : CauchySeq (fun n => (hf n).toLp (f n)) := by
    rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
    refine h.congr fun n => eLpNorm_congr_ae ?_
    exact ((hf n.1).coeFn_toLp.sub (hf n.2).coeFn_toLp).symm
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  have hgm := Lp.memLp g
  have hgm' := hgm.aestronglyMeasurable
  refine ⟨hgm'.mk g, hgm'.stronglyMeasurable_mk.measurable, hgm.ae_eq hgm'.ae_eq_mk, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hg
  refine hg.congr fun n => eLpNorm_congr_ae ?_
  exact (hf n).coeFn_toLp.sub hgm'.ae_eq_mk

private lemma walx_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} {f G : α → ℝ}
    (hG : Measurable G) (hGb : ∀ a, |G a| ≤ 1) (hf : MemLp f 2 μ) :
    MemLp (fun a => G a * f a) 2 μ := by
  refine hf.mono (hG.aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ fun a => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hGb a)

private lemma walx_int {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    {fn gn : ℕ → α → ℝ} (hfn : ∀ n, MemLp (fn n) 2 μ) (hgn : ∀ n, MemLp (gn n) 2 μ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {G : α → ℝ} (hG : Measurable G) (hGb : ∀ a, |G a| ≤ 1)
    (h : Tendsto (fun n => eLpNorm (fn n - f) 2 μ) atTop (𝓝 0))
    (h' : Tendsto (fun n => eLpNorm (gn n - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ a, G a * (fn n a * gn n a) ∂μ) atTop (𝓝 (∫ a, G a * (f a * g a) ∂μ)) := by
  have key : ∀ {u v : α → ℝ} (hu : MemLp (fun a => G a * u a) 2 μ) (hv : MemLp v 2 μ),
      inner ℝ (hv.toLp v) (hu.toLp _) = ∫ a, G a * (u a * v a) ∂μ := by
    intro u v hu hv
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with a h1 h2
    rw [h1, h2]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have h1 : Tendsto (fun n => (walx_bdd hG hGb (hfn n)).toLp _) atTop
      (𝓝 ((walx_bdd hG hGb hf).toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => eLpNorm_mono
        ((walx_bdd hG hGb (hfn n)).sub (walx_bdd hG hGb hf)).aestronglyMeasurable fun a => ?_
    simp only [Pi.sub_apply, ← mul_sub, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hGb a)
  have h2 : Tendsto (fun n => (hgn n).toLp _) atTop (𝓝 (hg.toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    exact h'
  have h3 := h2.inner (𝕜 := ℝ) h1
  rw [key] at h3
  exact h3.congr fun n => key _ _

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : Set (ℝ × ℝ) → Ω → ℝ}

/-- the integrand as a function on the product space -/
private noncomputable def walx_pr (E : WalshElementary F) : (ℝ × ℝ) × Ω → ℝ :=
  fun q => E.toProcess q.1 q.2

/-- difference of elementary integrands -/
private noncomputable def walx_sub (E E' : WalshElementary F) : WalshElementary F where
  n := E.n + E'.n
  start := Fin.append E.start E'.start
  stop := Fin.append E.stop E'.stop
  le := Fin.addCases (fun i => by simpa using E.le i) fun i => by simpa using E'.le i
  spatial := Fin.append E.spatial E'.spatial
  spatialMeas := Fin.addCases (fun i => by simpa using E.spatialMeas i)
    fun i => by simpa using E'.spatialMeas i
  spatialFin := Fin.addCases (fun i => by simpa using E.spatialFin i)
    fun i => by simpa using E'.spatialFin i
  coeff := Fin.append E.coeff fun i ω => -E'.coeff i ω
  coeffMeas := Fin.addCases
    (fun i => by rw [Fin.append_left, Fin.append_left]; exact E.coeffMeas i)
    fun i => by rw [Fin.append_right, Fin.append_right]; exact (E'.coeffMeas i).neg
  coeffBdd := Fin.addCases (fun i => by simpa using E.coeffBdd i)
    fun i => by simpa using E'.coeffBdd i

private lemma walx_sub_pr (E E' : WalshElementary F) (p : ℝ × ℝ) (ω : Ω) :
    (walx_sub E E').toProcess p ω = E.toProcess p ω - E'.toProcess p ω := by
  unfold WalshElementary.toProcess
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine (Fin.sum_univ_add _).trans ?_
  simp [walx_sub]

private lemma walx_sub_int (E E' : WalshElementary F) (ω : Ω) :
    (walx_sub E E').integral W ω = E.integral W ω - E'.integral W ω := by
  unfold WalshElementary.integral
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine (Fin.sum_univ_add _).trans ?_
  simp [walx_sub]

/-- the part of an elementary integrand after time `s` -/
private noncomputable def walx_aft (E : WalshElementary F) (s : ℝ≥0) : WalshElementary F where
  n := E.n
  start j := max (E.start j) s
  stop j := max (E.stop j) s
  le j := max_le_max_right s (E.le j)
  spatial := E.spatial
  spatialMeas := E.spatialMeas
  spatialFin := E.spatialFin
  coeff := E.coeff
  coeffMeas j := (E.coeffMeas j).mono (F.mono (le_max_left _ _))
  coeffBdd := E.coeffBdd

/-- the part of an elementary integrand before time `s` -/
private noncomputable def walx_bef (E : WalshElementary F) (s : ℝ≥0) : WalshElementary F where
  n := E.n
  start j := min (E.start j) s
  stop j := min (E.stop j) s
  le j := min_le_min_right s (E.le j)
  spatial := E.spatial
  spatialMeas := E.spatialMeas
  spatialFin := E.spatialFin
  coeff j ω := if E.start j ≤ s then E.coeff j ω else 0
  coeffMeas j := by
    by_cases h : E.start j ≤ s
    · simp only [h, ite_true]
      rw [min_eq_left h]
      exact E.coeffMeas j
    · simpa only [h, ite_false] using stronglyMeasurable_const
  coeffBdd j := by
    obtain ⟨C, hC⟩ := E.coeffBdd j
    refine ⟨C, fun ω => ?_⟩
    split_ifs
    · exact hC ω
    · simpa using (abs_nonneg _).trans (hC ω)

private lemma walx_aft_pr (E : WalshElementary F) (s : ℝ≥0) (p : ℝ × ℝ) (ω : Ω) :
    (walx_aft E s).toProcess p ω = if p.1 ≤ (s : ℝ) then 0 else E.toProcess p ω := by
  unfold WalshElementary.toProcess walx_aft
  split_ifs with h
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [indicator_of_notMem, mul_zero]
    rintro ⟨⟨h1, -⟩, -⟩
    simp only [NNReal.coe_max, max_lt_iff] at h1
    linarith [h1.2]
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine indicator_eq_indicator ?_ rfl
    simp only [mem_prod, mem_Ioc, NNReal.coe_max, max_lt_iff, le_max_iff]
    push Not at h
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3 | h3⟩, h4⟩
      · exact ⟨⟨h1, h3⟩, h4⟩
      · linarith
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨⟨h1, h⟩, Or.inl h2⟩, h3⟩

private lemma walx_bef_pr (E : WalshElementary F) (s : ℝ≥0) (p : ℝ × ℝ) (ω : Ω) :
    (walx_bef E s).toProcess p ω = if p.1 ≤ (s : ℝ) then E.toProcess p ω else 0 := by
  unfold WalshElementary.toProcess walx_bef
  split_ifs with h
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : E.start j ≤ s
    · simp only [hj, ite_true, min_eq_left hj]
      congr 1
      refine indicator_eq_indicator ?_ rfl
      simp only [mem_prod, mem_Ioc, NNReal.coe_min, le_min_iff, h, and_true]
    · simp only [hj, ite_false, zero_mul]
      rw [indicator_of_notMem, mul_zero]
      rintro ⟨⟨h1, -⟩, -⟩
      have h2 : (s : ℝ) < E.start j := by exact_mod_cast not_le.1 hj
      linarith
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [indicator_of_notMem, mul_zero]
    rintro ⟨⟨-, h1⟩, -⟩
    simp only [NNReal.coe_min, le_min_iff] at h1
    exact h h1.2

private lemma walx_pr_memLp [IsProbabilityMeasure P] (E : WalshElementary F) :
    MemLp (walx_pr E) 2 (volume.prod P) :=
  (memLp_two_iff_integrable_sq (elem_meas E).aestronglyMeasurable).2 (elem_sq_integrable E)

private lemma walx_iso1 [IsProbabilityMeasure P] (hW : IsWhiteNoise F P W)
    (E : WalshElementary F) :
    eLpNorm (E.integral W) 2 P = eLpNorm (walx_pr E) 2 (volume.prod P) := by
  have h := elem_cov hW E E 0 (fun _ => zero_le) (fun _ => zero_le) (G := fun _ => 1)
    measurable_const (by simp)
  simp only [one_mul, ← pow_two] at h
  have h1 := elem_memLp hW E
  have h2 := walx_pr_memLp (P := P) E
  rw [← integral_prod (fun q : (ℝ × ℝ) × Ω => E.toProcess q.1 q.2 ^ 2) (elem_sq_integrable E)] at h
  have h3 : eLpNorm (E.integral W) 2 P ^ 2 = eLpNorm (walx_pr E) 2 (volume.prod P) ^ 2 := by
    rw [← walx_sq _ h1.aestronglyMeasurable, ← walx_sq _ h2.aestronglyMeasurable,
      ← ofReal_integral_eq_lintegral_ofReal h1.integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _), h,
      ← ofReal_integral_eq_lintegral_ofReal h2.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
    rfl
  exact (ENNReal.pow_right_strictMono two_ne_zero).injective h3

private lemma walx_iso [IsProbabilityMeasure P] (hW : IsWhiteNoise F P W)
    (E E' : WalshElementary F) :
    eLpNorm (E.integral W - E'.integral W) 2 P =
      eLpNorm (walx_pr E - walx_pr E') 2 (volume.prod P) := by
  have h := walx_iso1 hW (walx_sub E E')
  have h1 : (walx_sub E E').integral W = E.integral W - E'.integral W :=
    funext fun ω => walx_sub_int E E' ω
  have h2 : walx_pr (walx_sub E E') = walx_pr E - walx_pr E' :=
    funext fun q => walx_sub_pr E E' q.1 q.2
  rwa [h1, h2] at h

private lemma walx_swap [IsProbabilityMeasure P] {f : (ℝ × ℝ) × Ω → ℝ} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ p, ENNReal.ofReal (f (p, ω) ^ 2) ∂volume ∂P = eLpNorm f 2 (volume.prod P) ^ 2 := by
  rw [← walx_sq _ hf.aestronglyMeasurable, lintegral_prod_symm]
  exact (hf.pow_const 2).ennreal_ofReal.aemeasurable

private theorem elem_isometry [IsProbabilityMeasure P] (hW : IsWhiteNoise F P W)
    (E E' : WalshElementary F) :
    MemLp (E.integral W) 2 P ∧
    ∫⁻ ω, ENNReal.ofReal ((E.integral W ω - E'.integral W ω) ^ 2) ∂P =
      ∫⁻ ω, ∫⁻ p, ENNReal.ofReal ((E.toProcess p ω - E'.toProcess p ω) ^ 2) ∂volume ∂P := by
  refine ⟨elem_memLp hW E, ?_⟩
  have h1 := walx_sq P (elem_memLp hW E |>.sub (elem_memLp hW E')).aestronglyMeasurable
  have h2 := walx_swap (P := P) (f := walx_pr E - walx_pr E') ((elem_meas E).sub (elem_meas E'))
  rw [walx_iso hW, ← h2] at h1
  exact h1

private lemma walx_iff [IsProbabilityMeasure P] (hW : IsWhiteNoise F P W)
    {H : ℝ × ℝ → Ω → ℝ} {Z : Ω → ℝ}
    (hH : Measurable (fun p : (ℝ × ℝ) × Ω => H p.1 p.2)) (hZ : AEStronglyMeasurable Z P)
    (E : ℕ → WalshElementary F) :
    (Tendsto (fun n => ∫⁻ ω, ∫⁻ p,
        ENNReal.ofReal (((E n).toProcess p ω - H p ω) ^ 2) ∂volume ∂P) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫⁻ ω,
        ENNReal.ofReal (((E n).integral W ω - Z ω) ^ 2) ∂P) atTop (𝓝 0)) ↔
    (Tendsto (fun n => eLpNorm (walx_pr (E n) - fun p : (ℝ × ℝ) × Ω => H p.1 p.2) 2
        (volume.prod P)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm ((E n).integral W - Z) 2 P) atTop (𝓝 0)) := by
  have e1 := fun n => walx_sq P ((elem_memLp hW (E n)).aestronglyMeasurable.sub hZ)
  have e2 := fun n => walx_swap (P := P) ((elem_meas (E n)).sub hH)
  exact (and_congr (tendsto_congr e2) (tendsto_congr e1)).trans (and_congr walx_sq0 walx_sq0)

private theorem walsh_memLp [IsProbabilityMeasure P] (hW : IsWhiteNoise F P W)
    {H : ℝ × ℝ → Ω → ℝ} {Z : Ω → ℝ}
    (hH : Measurable (fun p : (ℝ × ℝ) × Ω => H p.1 p.2)) (hZm : AEStronglyMeasurable Z P)
    (hZ : IsWalshIntegral F P W H Z) :
    MemLp Z 2 P ∧ Integrable (fun p : (ℝ × ℝ) × Ω => H p.1 p.2 ^ 2) (volume.prod P) := by
  obtain ⟨E, hE⟩ := hZ
  obtain ⟨h1, h2⟩ := (walx_iff hW hH hZm E).1 hE
  exact ⟨walx_memLp (fun n => elem_memLp hW (E n)) h2,
    (walx_memLp (fun n => walx_pr_memLp (E n)) h1).integrable_sq⟩

private lemma walx_aft_conv [IsProbabilityMeasure P] (hW : IsWhiteNoise F P W)
    {H : ℝ × ℝ → Ω → ℝ} {Z : Ω → ℝ}
    (hH : Measurable (fun p : (ℝ × ℝ) × Ω => H p.1 p.2)) (hZm : AEStronglyMeasurable Z P)
    (hZ : IsWalshIntegral F P W H Z) (s : ℝ≥0) (hs : ∀ p ω, p.1 ≤ (s : ℝ) → H p ω = 0) :
    ∃ E : ℕ → WalshElementary F, (∀ n j, s ≤ (E n).start j) ∧
      Tendsto (fun n => eLpNorm (walx_pr (E n) - fun p : (ℝ × ℝ) × Ω => H p.1 p.2) 2
        (volume.prod P)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm ((E n).integral W - Z) 2 P) atTop (𝓝 0) := by
  obtain ⟨E, hE⟩ := hZ
  obtain ⟨h1, h2⟩ := (walx_iff hW hH hZm E).1 hE
  have h3 : Tendsto (fun n => eLpNorm (walx_pr (walx_aft (E n) s) -
      fun p : (ℝ × ℝ) × Ω => H p.1 p.2) 2 (volume.prod P)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => eLpNorm_mono ((elem_meas (walx_aft (E n) s)).sub hH).aestronglyMeasurable
        fun q => ?_
    simp only [Pi.sub_apply, walx_pr, walx_aft_pr]
    split_ifs with h
    · simp [hs q.1 q.2 h]
    · exact le_rfl
  refine ⟨fun n => walx_aft (E n) s, fun n j => le_max_right _ _, h3, ?_⟩
  have h4 := (h3.add h1).add h2
  simp only [add_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le)
    fun n => ?_
  have e1 : (walx_aft (E n) s).integral W - Z =
      ((walx_aft (E n) s).integral W - (E n).integral W) + ((E n).integral W - Z) := by abel
  have m1 := (elem_memLp hW (walx_aft (E n) s)).aestronglyMeasurable
  have m2 := (elem_memLp hW (E n)).aestronglyMeasurable
  simp only
  rw [e1]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  gcongr
  rw [walx_iso hW]
  have e2 : walx_pr (walx_aft (E n) s) - walx_pr (E n) =
      (walx_pr (walx_aft (E n) s) - fun p : (ℝ × ℝ) × Ω => H p.1 p.2) -
        (walx_pr (E n) - fun p : (ℝ × ℝ) × Ω => H p.1 p.2) := by abel
  rw [e2]
  exact eLpNorm_sub_le (by norm_num)

private theorem walsh_mean [IsProbabilityMeasure P] (hW : IsWhiteNoise F P W)
    {H : ℝ × ℝ → Ω → ℝ} {Z : Ω → ℝ}
    (hH : Measurable (fun p : (ℝ × ℝ) × Ω => H p.1 p.2)) (hZm : AEStronglyMeasurable Z P)
    (hZ : IsWalshIntegral F P W H Z) (s : ℝ≥0) (hs : ∀ p ω, p.1 ≤ (s : ℝ) → H p ω = 0)
    {G : Ω → ℝ} (hG : Measurable[F s] G) (hGb : ∀ ω, |G ω| ≤ 1) : ∫ ω, G ω * Z ω ∂P = 0 := by
  have hZ2 := (walsh_memLp hW hH hZm hZ).1
  obtain ⟨E, hE, -, h2⟩ := walx_aft_conv hW hH hZm hZ s hs
  have h3 := walx_int (g := fun _ => 1) (fun n => elem_memLp hW (E n))
    (gn := fun _ _ => 1) (fun _ => memLp_const 1) hZ2 (memLp_const 1)
    (hG.mono (F.le s) le_rfl) hGb h2 (by simp)
  simp only [mul_one] at h3
  refine tendsto_nhds_unique h3 ?_
  simp only [elem_mean hW (E _) s (hE _) hG hGb]
  exact tendsto_const_nhds

private theorem walsh_cov [IsProbabilityMeasure P] (hW : IsWhiteNoise F P W)
    {H H' : ℝ × ℝ → Ω → ℝ} {Z Z' : Ω → ℝ}
    (hH : Measurable (fun p : (ℝ × ℝ) × Ω => H p.1 p.2)) (hZm : AEStronglyMeasurable Z P)
    (hH' : Measurable (fun p : (ℝ × ℝ) × Ω => H' p.1 p.2)) (hZm' : AEStronglyMeasurable Z' P)
    (hZ : IsWalshIntegral F P W H Z) (hZ' : IsWalshIntegral F P W H' Z')
    (s : ℝ≥0) (hs : ∀ p ω, p.1 ≤ (s : ℝ) → H p ω = 0) (hs' : ∀ p ω, p.1 ≤ (s : ℝ) → H' p ω = 0)
    {G : Ω → ℝ} (hG : Measurable[F s] G) (hGb : ∀ ω, |G ω| ≤ 1) :
    ∫ ω, G ω * (Z ω * Z' ω) ∂P = ∫ p, ∫ ω, G ω * (H p ω * H' p ω) ∂P := by
  have hGm : Measurable G := hG.mono (F.le s) le_rfl
  have hGm' : Measurable fun q : (ℝ × ℝ) × Ω => G q.2 := hGm.comp measurable_snd
  obtain ⟨m1, m2⟩ := walsh_memLp hW hH hZm hZ
  obtain ⟨m1', m2'⟩ := walsh_memLp hW hH' hZm' hZ'
  replace m2 := (memLp_two_iff_integrable_sq hH.aestronglyMeasurable).2 m2
  replace m2' := (memLp_two_iff_integrable_sq hH'.aestronglyMeasurable).2 m2'
  obtain ⟨E, hE, h1, h2⟩ := walx_aft_conv hW hH hZm hZ s hs
  obtain ⟨E', hE', h1', h2'⟩ := walx_aft_conv hW hH' hZm' hZ' s hs'
  have h3 := walx_int (fun n => elem_memLp hW (E n)) (fun n => elem_memLp hW (E' n)) m1 m1'
    hGm hGb h2 h2'
  have h4 := walx_int (fun n => walx_pr_memLp (E n)) (fun n => walx_pr_memLp (E' n)) m2 m2'
    hGm' (fun q => hGb q.2) h1 h1'
  have fub : ∀ {f g : (ℝ × ℝ) × Ω → ℝ}, MemLp f 2 (volume.prod P) → MemLp g 2 (volume.prod P) →
      ∫ q, G q.2 * (f q * g q) ∂(volume.prod P) = ∫ p, ∫ ω, G ω * (f (p, ω) * g (p, ω)) ∂P := by
    intro f g hf hg
    refine integral_prod (fun q => G q.2 * (f q * g q)) ?_
    refine ((walx_bdd hGm' (fun q => hGb q.2) hf).integrable_mul hg).congr (ae_of_all _ fun q => ?_)
    simp only [Pi.mul_apply, mul_assoc]
  rw [fub m2 m2'] at h4
  refine tendsto_nhds_unique h3 (h4.congr fun n => ?_)
  rw [fub (walx_pr_memLp (E n)) (walx_pr_memLp (E' n))]
  exact (elem_cov hW (E n) (E' n) s (hE n) (hE' n) hG hGb).symm

private theorem walsh_cut [IsProbabilityMeasure P] (hW : IsWhiteNoise F P W)
    {H : ℝ × ℝ → Ω → ℝ} {Z : Ω → ℝ}
    (hH : Measurable (fun p : (ℝ × ℝ) × Ω => H p.1 p.2)) (hZm : AEStronglyMeasurable Z P)
    (hZ : IsWalshIntegral F P W H Z) (s : ℝ≥0) : ∃ Z₁ : Ω → ℝ, Measurable Z₁ ∧
      IsWalshIntegral F P W (fun p ω => if p.1 ≤ (s : ℝ) then H p ω else 0) Z₁ ∧
      IsWalshIntegral F P W (fun p ω => if p.1 ≤ (s : ℝ) then 0 else H p ω)
        (fun ω => Z ω - Z₁ ω) := by
  obtain ⟨E, hE⟩ := hZ
  obtain ⟨h1, h2⟩ := (walx_iff hW hH hZm E).1 hE
  have hms : MeasurableSet {q : (ℝ × ℝ) × Ω | q.1.1 ≤ (s : ℝ)} :=
    measurableSet_le measurable_fst.fst measurable_const
  have hb : Measurable fun q : (ℝ × ℝ) × Ω => if q.1.1 ≤ (s : ℝ) then H q.1 q.2 else 0 :=
    Measurable.ite hms hH measurable_const
  have ha : Measurable fun q : (ℝ × ℝ) × Ω => if q.1.1 ≤ (s : ℝ) then 0 else H q.1 q.2 :=
    Measurable.ite hms measurable_const hH
  have h3 : Tendsto (fun n => eLpNorm (walx_pr (walx_bef (E n) s) -
      fun q : (ℝ × ℝ) × Ω => if q.1.1 ≤ (s : ℝ) then H q.1 q.2 else 0) 2 (volume.prod P))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => eLpNorm_mono ((elem_meas (walx_bef (E n) s)).sub hb).aestronglyMeasurable
        fun q => ?_
    simp only [Pi.sub_apply, walx_pr, walx_bef_pr]
    split_ifs with h
    · exact le_rfl
    · simp
  have h4 : Tendsto (fun n => eLpNorm (walx_pr (walx_aft (E n) s) -
      fun q : (ℝ × ℝ) × Ω => if q.1.1 ≤ (s : ℝ) then 0 else H q.1 q.2) 2 (volume.prod P))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => eLpNorm_mono ((elem_meas (walx_aft (E n) s)).sub ha).aestronglyMeasurable
        fun q => ?_
    simp only [Pi.sub_apply, walx_pr, walx_aft_pr]
    split_ifs with h
    · simp
    · exact le_rfl
  have mb := fun n => elem_memLp hW (walx_bef (E n) s)
  obtain ⟨Z₁, hZ₁, hZ₂, h5⟩ := walx_lim mb (by
    have h6 := (h3.comp tendsto_fst).add (h3.comp tendsto_snd)
    rw [prod_atTop_atTop_eq, add_zero] at h6
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6 (fun _ => zero_le)
      fun n => ?_
    simp only [Function.comp]
    rw [walx_iso hW, ← sub_sub_sub_cancel_right _ _
      (fun q : (ℝ × ℝ) × Ω => if q.1.1 ≤ (s : ℝ) then H q.1 q.2 else 0)]
    exact eLpNorm_sub_le (by norm_num))
  refine ⟨Z₁, hZ₁,
    ⟨fun n => walx_bef (E n) s, (walx_iff hW hb hZ₁.aestronglyMeasurable _).2 ⟨h3, h5⟩⟩,
    ⟨fun n => walx_aft (E n) s, (walx_iff hW ha (hZm.sub hZ₁.aestronglyMeasurable) _).2 ⟨h4, ?_⟩⟩⟩
  have h7 := h2.add h5
  rw [add_zero] at h7
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 (fun _ => zero_le)
    fun n => ?_
  have m2 := (elem_memLp hW (E n)).aestronglyMeasurable
  have e0 : eLpNorm ((walx_aft (E n) s).integral W -
      (walx_sub (E n) (walx_bef (E n) s)).integral W) 2 P = 0 := by
    rw [walx_iso hW]
    have e : walx_pr (walx_aft (E n) s) - walx_pr (walx_sub (E n) (walx_bef (E n) s)) = 0 := by
      funext q
      simp only [Pi.sub_apply, walx_pr, walx_aft_pr, walx_sub_pr, walx_bef_pr, Pi.zero_apply]
      split_ifs <;> simp
    rw [e, eLpNorm_zero]
  rw [eLpNorm_eq_zero_iff two_ne_zero] at e0
  have e1 : (walx_aft (E n) s).integral W - (Z - Z₁) =ᵐ[P]
      ((E n).integral W - Z) - ((walx_bef (E n) s).integral W - Z₁) := by
    filter_upwards [e0] with ω hω
    simp only [Pi.sub_apply, Pi.zero_apply, walx_sub_int] at hω ⊢
    linarith
  simp only
  rw [eLpNorm_congr_ae e1]
  exact eLpNorm_sub_le (by norm_num)
end WALX

/-! ### From the mild equation to the martingale problem -/

section SEM
/-! deterministic part -/
/-- iterated drift integral -/
private noncomputable def semD (g : ℝ → ℝ → ℝ) (T s x : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..s, ∫ y, heatKernel (T - r) (x - y) * g r y

private lemma sem_mass {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : ∫ y, heatKernel t (x - y) ≤ 1 := by
  rcases ht.eq_or_lt with rfl | h
  · simp [heatKernel]
  · exact (hk_integral h x).le

private lemma sem_in_le {g : ℝ → ℝ} {C t : ℝ} (hC : 0 ≤ C) (hg : ∀ y, |g y| ≤ C) (ht : 0 ≤ t)
    (x : ℝ) :
    |∫ y, heatKernel t (x - y) * g y| ≤ C := by
  calc |∫ y, heatKernel t (x - y) * g y| ≤ ∫ y, heatKernel t (x - y) * C := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ((hk_integrable t x).mul_const C)
          (ae_of_all _ fun y => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk_nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (hg y) (hk_nonneg _ _)
    _ = (∫ y, heatKernel t (x - y)) * C := integral_mul_const _ _
    _ ≤ 1 * C := mul_le_mul_of_nonneg_right (sem_mass ht x) hC
    _ = C := one_mul C

private lemma sem_K_int (T x a b : ℝ) (hb : b ≤ T) :
    Integrable (fun p : ℝ × ℝ => heatKernel (T - p.1) (x - p.2))
      ((volume.restrict (Ioc a b)).prod volume) := by
  have hm : Measurable (fun p : ℝ × ℝ => heatKernel (T - p.1) (x - p.2)) :=
    hk_meas.comp ((measurable_const.sub measurable_fst).prodMk
      (measurable_const.sub measurable_snd))
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun r => hk_integrable (T - r) x, ?_⟩
  refine Integrable.of_bound (C := 1) ?_ ?_
  · exact (hm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => ?_)
    have h1 : ∀ y, ‖heatKernel (T - r) (x - y)‖ = heatKernel (T - r) (x - y) := fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hk_nonneg _ _)]
    simp only [h1]
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y => hk_nonneg _ _)]
    exact sem_mass (by linarith [hr.2]) x

private lemma sem_Kg_int {g : ℝ → ℝ → ℝ} {C : ℝ} (hg : Measurable fun p : ℝ × ℝ => g p.1 p.2)
    (hgb : ∀ r y, |g r y| ≤ C) (T x a b : ℝ) (hb : b ≤ T) :
    Integrable (fun p : ℝ × ℝ => heatKernel (T - p.1) (x - p.2) * g p.1 p.2)
      ((volume.restrict (Ioc a b)).prod volume) :=
  (sem_K_int T x a b hb).mul_bdd hg.aestronglyMeasurable (ae_of_all _ fun p => hgb p.1 p.2)

private lemma sem_D_ii {g : ℝ → ℝ → ℝ} {C : ℝ} (hg : Measurable fun p : ℝ × ℝ => g p.1 p.2)
    (hgb : ∀ r y, |g r y| ≤ C) (T x a b : ℝ) (hab : a ≤ b) (hb : b ≤ T) :
    IntervalIntegrable (fun r => ∫ y, heatKernel (T - r) (x - y) * g r y) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (sem_Kg_int hg hgb T x a b hb).integral_prod_left

private lemma sem_D_sub {g : ℝ → ℝ → ℝ} {C : ℝ} (hg : Measurable fun p : ℝ × ℝ => g p.1 p.2)
    (hgb : ∀ r y, |g r y| ≤ C) (T x s s' : ℝ) (hs : 0 ≤ s) (hss : s ≤ s') (hs' : s' ≤ T) :
    semD g T s' x - semD g T s x = ∫ r in s..s', ∫ y, heatKernel (T - r) (x - y) * g r y :=
  intervalIntegral.integral_interval_sub_left (sem_D_ii hg hgb T x 0 s' (hs.trans hss) hs')
    (sem_D_ii hg hgb T x 0 s hs (hss.trans hs'))

private lemma sem_D_le {g : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hgb : ∀ r y, |g r y| ≤ C) (s x : ℝ) (hs : 0 ≤ s) : |semD g s s x| ≤ C * s := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s) (C := C)
    (f := fun r => ∫ y, heatKernel (s - r) (x - y) * g r y) (fun r hr => by
      rw [uIoc_of_le hs] at hr
      exact sem_in_le hC (hgb r) (by linarith [hr.2]) x)
  simpa [semD, abs_of_nonneg hs] using this

private lemma sem_comp {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hg : Measurable g) (hgb : ∀ y, |g y| ≤ C)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    ∫ y, heatKernel a (x - y) * ∫ z, heatKernel b (y - z) * g z =
      ∫ z, heatKernel (a + b) (x - z) * g z := by
  have hC1 : (0 : ℝ) < C + 1 := by linarith
  have h := ha_comp ha.le hb.le (g := fun z => (C + 1)⁻¹ * g z) (hg.const_mul _) (fun y => by
    rw [abs_mul, abs_of_pos (inv_pos.2 hC1), inv_mul_le_iff₀ hC1]; linarith [hgb y]) x
  simp only [WrightFisherSPDE.ha, ha.ne', hb.ne', (add_pos ha hb).ne', ite_false,
      mul_left_comm _ (C + 1)⁻¹,
    integral_const_mul] at h
  exact mul_left_cancel₀ (inv_ne_zero hC1.ne') h

private lemma sem_D_comp {g : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : Measurable fun p : ℝ × ℝ => g p.1 p.2)
    (hgb : ∀ r y, |g r y| ≤ C) (T x s : ℝ) (hs : 0 < s) (hsT : s < T) :
    ∫ y, heatKernel (T - s) (x - y) * semD g s s y = semD g T s x := by
  have hm : Measurable (fun p : ℝ × ℝ => ∫ z, heatKernel (s - p.2) (p.1 - z) * g p.2 z) := by
    refine (StronglyMeasurable.integral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ =>
      heatKernel (s - q.1.2) (q.1.1 - q.2) * g q.1.2 q.2) ?_).measurable
    refine Measurable.stronglyMeasurable (Measurable.mul ?_ ?_)
    · exact hk_meas.comp ((measurable_const.sub (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_fst.comp measurable_fst).sub measurable_snd))
    · exact hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hint : Integrable (Function.uncurry fun y r => heatKernel (T - s) (x - y) *
      ∫ z, heatKernel (s - r) (y - z) * g r z) (volume.prod (volume.restrict (Ioc 0 s))) := by
    refine ((hk_integrable (T - s) x).comp_fst (volume.restrict (Ioc 0 s))).mul_bdd (c := C)
      hm.aestronglyMeasurable ?_
    have : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Ioc 0 s))), p.2 ∈ Ioc 0 s :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [this] with p hp
    exact sem_in_le hC (hgb p.2) (by linarith [hp.2]) p.1
  have h0 : ∀ y, heatKernel (T - s) (x - y) * semD g s s y = ∫ r in Ioc 0 s,
      heatKernel (T - s) (x - y) * ∫ z, heatKernel (s - r) (y - z) * g r z := fun y => by
    rw [semD, intervalIntegral.integral_of_le hs.le, integral_const_mul]
  simp only [h0]
  rw [integral_integral_swap hint, semD, intervalIntegral.integral_of_le hs.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have := sem_comp hC (g := g r) (hg.comp (measurable_const.prodMk measurable_id)) (hgb r)
    (a := T - s) (b := s - r) (by linarith) (by linarith [hr.2]) x
  simp only [show T - s + (s - r) = T - r by ring] at this
  simpa using this

/-! Walsh integrals -/
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {B f : ℝ → ℝ} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {W : Set (ℝ × ℝ) → Ω → ℝ} {u : ℝ≥0 → ℝ → Ω → ℝ} {C : ℝ}

/-- a well-behaved Walsh integral -/
private structure SemI (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : Set (ℝ × ℝ) → Ω → ℝ)
    (H : ℝ × ℝ → Ω → ℝ) (Z : Ω → ℝ) : Prop where
  hm : Measurable fun p : (ℝ × ℝ) × Ω => H p.1 p.2
  zm : AEStronglyMeasurable Z P
  wi : IsWalshIntegral F P W H Z
  h0 : ∀ p ω, p.1 ≤ 0 → H p ω = 0

private lemma sem_congr {H : ℝ × ℝ → Ω → ℝ} {Z Z' : Ω → ℝ} (h : SemI F P W H Z) (hZ : Z =ᵐ[P] Z') :
    SemI F P W H Z' := by
  refine ⟨h.hm, h.zm.congr hZ, ?_, h.h0⟩
  obtain ⟨E, h1, h2⟩ := h.wi
  refine ⟨E, h1, h2.congr fun n => lintegral_congr_ae ?_⟩
  filter_upwards [hZ] with ω hω
  rw [hω]

private lemma sem_cov [IsProbabilityMeasure P] (hW : IsWhiteNoise F P W) {H H' : ℝ × ℝ → Ω → ℝ}
    {Z Z' : Ω → ℝ} (h : SemI F P W H Z) (h' : SemI F P W H' Z') :
    ∫ ω, Z ω * Z' ω ∂P = ∫ p, ∫ ω, H p ω * H' p ω ∂P := by
  have := walsh_cov hW h.hm h.zm h'.hm h'.zm h.wi h'.wi 0 (by simpa using h.h0)
    (by simpa using h'.h0) (G := fun _ => 1) measurable_const (by simp)
  simpa using this

private lemma sem_HH [IsProbabilityMeasure P] (hW : IsWhiteNoise F P W) {H H' : ℝ × ℝ → Ω → ℝ}
    {Z Z' : Ω → ℝ} (h : SemI F P W H Z) (h' : SemI F P W H' Z') :
    Integrable (fun p : (ℝ × ℝ) × Ω => H p.1 p.2 * H' p.1 p.2) (volume.prod P) :=
  ((memLp_two_iff_integrable_sq h.hm.aestronglyMeasurable).2
    (walsh_memLp hW h.hm h.zm h.wi).2).integrable_mul
  ((memLp_two_iff_integrable_sq h'.hm.aestronglyMeasurable).2
    (walsh_memLp hW h'.hm h'.zm h'.wi).2)

private lemma sem_sq0 [IsProbabilityMeasure P] {Z Z' : Ω → ℝ} (h : MemLp Z 2 P) (h' : MemLp Z' 2 P)
    (h1 : ∫ ω, Z ω * Z ω ∂P = ∫ ω, Z ω * Z' ω ∂P) (h2 : ∫ ω, Z' ω * Z ω ∂P = ∫ ω, Z' ω * Z' ω ∂P) :
    Z =ᵐ[P] Z' := by
  have i1 := h.integrable_mul h
  have i2 := h.integrable_mul h'
  have i3 := h'.integrable_mul h'
  have i4 := h'.integrable_mul h
  have hs : ∫ ω, (Z ω - Z' ω) ^ 2 ∂P = 0 := by
    have : ∀ ω, (Z ω - Z' ω) ^ 2 = (Z * Z - Z * Z') ω + (Z' * Z' - Z' * Z) ω := fun ω => by
      simp only [Pi.sub_apply, Pi.mul_apply]; ring
    simp only [this]
    rw [integral_add (i1.sub i2) (i3.sub i4), integral_sub' i1 i2, integral_sub' i3 i4]
    simp only [Pi.mul_apply]
    linarith
  have hs' := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg ((Z - Z') ω))
    (h.sub h').integrable_sq).1 hs
  filter_upwards [hs'] with ω hω
  have : (Z ω - Z' ω) ^ 2 = 0 := hω
  linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]

private lemma sem_unique [IsProbabilityMeasure P] (hW : IsWhiteNoise F P W) {H : ℝ × ℝ → Ω → ℝ}
    {Z Z' : Ω → ℝ} (h : SemI F P W H Z) (h' : SemI F P W H Z') : Z =ᵐ[P] Z' :=
  sem_sq0 (walsh_memLp hW h.hm h.zm h.wi).1 (walsh_memLp hW h'.hm h'.zm h'.wi).1
    ((sem_cov hW h h).trans (sem_cov hW h h').symm)
    ((sem_cov hW h' h).trans (sem_cov hW h' h').symm)

/-- the key covariance identity: `∫ q V` pairs with every Walsh integral like `Z₁` does -/
private lemma sem_key [IsProbabilityMeasure P] (hW : IsWhiteNoise F P W) {q : ℝ → ℝ}
    (hqm : Measurable q) (hq : Integrable q) (hq0 : ∀ y, 0 ≤ q y)
    {N : ℝ → ℝ × ℝ → Ω → ℝ} {V : ℝ → Ω → ℝ} {M : ℝ}
    (hNm : Measurable fun p : ℝ × ((ℝ × ℝ) × Ω) => N p.1 p.2.1 p.2.2) (hN0 : ∀ y p ω, 0 ≤ N y p ω)
    (hVm : Measurable fun p : ℝ × Ω => V p.1 p.2) (hVb : ∀ y ω, |V y ω| ≤ M)
    (hV : ∀ y, SemI F P W (N y) (V y)) {H₁ : ℝ × ℝ → Ω → ℝ} {Z₁ : Ω → ℝ} (h₁ : SemI F P W H₁ Z₁)
    (hH₁ : ∀ᵐ p : ℝ × ℝ, ∀ ω, ∫ y, q y * N y p ω = H₁ p ω)
    {H' : ℝ × ℝ → Ω → ℝ} {Y : Ω → ℝ} (h' : SemI F P W H' Y) (hH' : ∀ p ω, 0 ≤ H' p ω) :
    ∫ ω, Y ω * (∫ y, q y * V y ω) ∂P = ∫ ω, Y ω * Z₁ ω ∂P := by
  have hY : Integrable Y P := (walsh_memLp hW h'.hm h'.zm h'.wi).1.integrable one_le_two
  have i1 : Integrable (Function.uncurry fun (ω : Ω) (y : ℝ) => q y * (Y ω * V y ω))
      (P.prod volume) := by
    have := (hY.mul_prod hq).mul_bdd (g := fun z : Ω × ℝ => V z.2 z.1) (c := M)
      (hVm.comp measurable_swap).aestronglyMeasurable (ae_of_all _ fun z => hVb _ _)
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only [Function.uncurry]; ring
  have i2 : Integrable (Function.uncurry fun (y : ℝ) (z : (ℝ × ℝ) × Ω) =>
      q y * (H' z.1 z.2 * N y z.1 z.2)) (volume.prod (volume.prod P)) := by
    have hm : Measurable (Function.uncurry fun (y : ℝ) (z : (ℝ × ℝ) × Ω) =>
        q y * (H' z.1 z.2 * N y z.1 z.2)) :=
      (hqm.comp measurable_fst).mul ((h'.hm.comp measurable_snd).mul hNm)
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun y => (sem_HH hW h' (hV y)).const_mul (q y), ?_⟩
    refine i1.integral_prod_right.congr (ae_of_all _ fun y => ?_)
    simp only [Function.uncurry]
    rw [integral_const_mul, sem_cov hW h' (hV y),
      ← integral_prod (fun z : (ℝ × ℝ) × Ω => H' z.1 z.2 * N y z.1 z.2) (sem_HH hW h' (hV y)),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    exact (Real.norm_of_nonneg (mul_nonneg (hq0 y) (mul_nonneg (hH' _ _) (hN0 _ _ _)))).symm
  calc ∫ ω, Y ω * (∫ y, q y * V y ω) ∂P = ∫ ω, (∫ y, q y * (Y ω * V y ω)) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only [← integral_const_mul, mul_left_comm]
    _ = ∫ y, ∫ ω, q y * (Y ω * V y ω) ∂P := integral_integral_swap i1
    _ = ∫ y, ∫ z : (ℝ × ℝ) × Ω, q y * (H' z.1 z.2 * N y z.1 z.2) ∂(volume.prod P) := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [integral_const_mul]
        rw [sem_cov hW h' (hV y), integral_prod _ (sem_HH hW h' (hV y))]
    _ = ∫ z : (ℝ × ℝ) × Ω, (∫ y, q y * (H' z.1 z.2 * N y z.1 z.2)) ∂(volume.prod P) :=
        integral_integral_swap i2
    _ = ∫ z : (ℝ × ℝ) × Ω, H' z.1 z.2 * H₁ z.1 z.2 ∂(volume.prod P) := by
        refine integral_congr_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hH₁] with z hz
        rw [← hz z.2, ← integral_const_mul]
        simp only [mul_left_comm]
    _ = ∫ ω, Y ω * Z₁ ω ∂P := by
        rw [sem_cov hW h' h₁, integral_prod _ (sem_HH hW h' h₁)]

private lemma sem_avg [IsProbabilityMeasure P] (hW : IsWhiteNoise F P W) {q : ℝ → ℝ}
    (hqm : Measurable q) (hq : Integrable q) (hq0 : ∀ y, 0 ≤ q y)
    {N : ℝ → ℝ × ℝ → Ω → ℝ} {V : ℝ → Ω → ℝ} {M : ℝ}
    (hNm : Measurable fun p : ℝ × ((ℝ × ℝ) × Ω) => N p.1 p.2.1 p.2.2) (hN0 : ∀ y p ω, 0 ≤ N y p ω)
    (hVm : Measurable fun p : ℝ × Ω => V p.1 p.2) (hVb : ∀ y ω, |V y ω| ≤ M)
    (hV : ∀ y, SemI F P W (N y) (V y)) {H₁ : ℝ × ℝ → Ω → ℝ} {Z₁ : Ω → ℝ} (h₁ : SemI F P W H₁ Z₁)
    (hH0 : ∀ p ω, 0 ≤ H₁ p ω)
    (hH₁ : ∀ᵐ p : ℝ × ℝ, ∀ ω, ∫ y, q y * N y p ω = H₁ p ω) :
    SemI F P W H₁ (fun ω => ∫ y, q y * V y ω) := by
  have hZ₁ := (walsh_memLp hW h₁.hm h₁.zm h₁.wi).1
  have hAm : Measurable (fun ω => ∫ y, q y * V y ω) :=
    (StronglyMeasurable.integral_prod_right' (f := fun z : Ω × ℝ => q z.2 * V z.2 z.1)
      ((hqm.comp measurable_snd).mul (hVm.comp measurable_swap)).stronglyMeasurable).measurable
  have hAb : ∀ ω, ‖∫ y, q y * V y ω‖ ≤ ∫ y, q y * M := fun ω => by
    refine norm_integral_le_of_norm_le (hq.mul_const M) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq0 y)]
    exact mul_le_mul_of_nonneg_left (hVb y ω) (hq0 y)
  have hA : MemLp (fun ω => ∫ y, q y * V y ω) 2 P :=
    MemLp.of_bound hAm.aestronglyMeasurable _ (ae_of_all _ hAb)
  have k := fun {H' : ℝ × ℝ → Ω → ℝ} {Y : Ω → ℝ} (h' : SemI F P W H' Y)
    (hH' : ∀ p ω, 0 ≤ H' p ω) => sem_key hW hqm hq hq0 hNm hN0 hVm hVb hV h₁ hH₁ h' hH'
  refine sem_congr h₁ (sem_sq0 hZ₁ hA (k h₁ hH0).symm ?_)
  have key : ∀ X : Ω → ℝ, Integrable X P → ∫ ω, (∫ y, q y * V y ω) * X ω ∂P =
      ∫ y, q y * ∫ ω, V y ω * X ω ∂P := fun X hX => by
    have i1 : Integrable (Function.uncurry fun (ω : Ω) (y : ℝ) => q y * (V y ω * X ω))
        (P.prod volume) := by
      have := (hX.mul_prod hq).mul_bdd (g := fun z : Ω × ℝ => V z.2 z.1) (c := M)
        (hVm.comp measurable_swap).aestronglyMeasurable (ae_of_all _ fun z => hVb _ _)
      refine this.congr (ae_of_all _ fun z => ?_)
      simp only [Function.uncurry]; ring
    simp only [← integral_const_mul]
    rw [← integral_integral_swap i1]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [← integral_mul_const, mul_assoc]
  rw [key _ (hZ₁.integrable one_le_two), key _ (hA.integrable one_le_two)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [k (hV y) (hN0 y)]

/-! from the mild equation to the averaged field -/
/-- the cut noise integrand -/
private noncomputable def semH (u : ℝ≥0 → ℝ → Ω → ℝ) (T x a b : ℝ) : ℝ × ℝ → Ω → ℝ := fun p ω =>
  Set.indicator (Ioc a b) (fun _ => 1) p.1 *
    (heatKernel (T - p.1) (x - p.2) * wfNoise (u p.1.toNNReal p.2 ω))

/-- the averaged field minus its deterministic and drift parts -/
private noncomputable def semI (B f : ℝ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) (T : ℝ) (s : ℝ≥0) (x : ℝ)
    (ω : Ω) : ℝ :=
  ha (T - s) (fun y => u s y ω) x - ha T f x - semD (fun r y => B (u r.toNNReal y ω)) T s x

private lemma sem_noise_sq {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    wfNoise z * wfNoise z = z * (1 - z) :=
  Real.mul_self_sqrt (mul_nonneg hz.1 (by linarith [hz.2]))

private lemma sem_u (h : Mild B f P F W u) :
    Measurable (fun p : (ℝ≥0 × ℝ) × Ω => u p.1.1 p.1.2 p.2) :=
  field_meas (fun t x => (h.adapted t x).mono (F.le t) le_rfl) h.cont

private lemma sem_ur (h : Mild B f P F W u) :
    Measurable (fun p : (ℝ × ℝ) × Ω => u p.1.1.toNNReal p.1.2 p.2) :=
  (sem_u h).comp (((measurable_real_toNNReal.comp (measurable_fst.comp measurable_fst)).prodMk
    (measurable_snd.comp measurable_fst)).prodMk measurable_snd)

private lemma sem_H_meas (h : Mild B f P F W u) (T a b : ℝ) :
    Measurable fun p : ℝ × ((ℝ × ℝ) × Ω) => semH u T p.1 a b p.2.1 p.2.2 := by
  have h1 : Measurable fun r : ℝ => Set.indicator (Ioc a b) (fun _ => (1 : ℝ)) r :=
    measurable_const.indicator measurableSet_Ioc
  have h2 : Measurable wfNoise := by unfold wfNoise; fun_prop
  have h3 : Measurable fun p : ℝ × ((ℝ × ℝ) × Ω) => heatKernel (T - p.2.1.1) (p.1 - p.2.1.2) :=
    hk_meas.comp (f := fun p : ℝ × ((ℝ × ℝ) × Ω) => (T - p.2.1.1, p.1 - p.2.1.2)) (by fun_prop)
  exact (h1.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).mul
    (h3.mul (h2.comp ((sem_ur h).comp measurable_snd)))

private lemma sem_H_meas' (h : Mild B f P F W u) (T x a b : ℝ) :
    Measurable fun p : (ℝ × ℝ) × Ω => semH u T x a b p.1 p.2 :=
  (sem_H_meas h T a b).comp (f := fun q : (ℝ × ℝ) × Ω => (x, q))
    (measurable_const.prodMk measurable_id)

omit mΩ in
private lemma sem_H_nonneg (T x a b : ℝ) (p : ℝ × ℝ) (ω : Ω) : 0 ≤ semH u T x a b p ω :=
  mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (mul_nonneg (hk_nonneg _ _) (Real.sqrt_nonneg _))

omit mΩ in
private lemma sem_H_zero {T x a b : ℝ} {p : ℝ × ℝ} (hp : p.1 ≤ a) (ω : Ω) :
    semH u T x a b p ω = 0 := by
  simp [semH, Set.indicator, not_lt.2 hp]

private lemma sem_DM (hB : Measurable B) (h : Mild B f P F W u) (T : ℝ) (s : ℝ≥0) :
    Measurable fun p : ℝ × Ω => semD (fun r y => B (u r.toNNReal y p.2)) T s p.1 := by
  simp only [semD, intervalIntegral.integral_of_le s.coe_nonneg]
  refine (StronglyMeasurable.integral_prod_right' (f := fun q : (ℝ × Ω) × ℝ =>
    ∫ y, heatKernel (T - q.2) (q.1.1 - y) * B (u q.2.toNNReal y q.1.2)) ?_).measurable
  refine StronglyMeasurable.integral_prod_right' (f := fun q : ((ℝ × Ω) × ℝ) × ℝ =>
    heatKernel (T - q.1.2) (q.1.1.1 - q.2) * B (u q.1.2.toNNReal q.2 q.1.1.2)) ?_
  refine Measurable.stronglyMeasurable (Measurable.mul (hk_meas.comp
    (f := fun q : ((ℝ × Ω) × ℝ) × ℝ => (T - q.1.2, q.1.1.1 - q.2)) (by fun_prop)) ?_)
  exact hB.comp ((sem_ur h).comp (g := fun p : (ℝ × ℝ) × Ω => u p.1.1.toNNReal p.1.2 p.2)
    (f := fun q : ((ℝ × Ω) × ℝ) × ℝ => ((q.1.2, q.2), q.1.1.2)) (by fun_prop))

private lemma sem_gm (hB : Measurable B) (h : Mild B f P F W u) (ω : Ω) :
    Measurable fun p : ℝ × ℝ => B (u p.1.toNNReal p.2 ω) :=
  hB.comp ((sem_ur h).comp (measurable_id.prodMk measurable_const))

private lemma sem_um (h : Mild B f P F W u) (s : ℝ≥0) :
    Measurable fun p : ℝ × Ω => u s p.1 p.2 :=
  (sem_u h).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

private lemma sem_haM (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (s : ℝ≥0) :
    Measurable (ha s f) := by
  refine Continuous.measurable ?_
  exact (ha_cont hf hfm).comp_continuous (f := fun y : ℝ => ((s : ℝ), y)) (by fun_prop)
    (fun y => ⟨s.coe_nonneg, trivial⟩)

omit mΩ in
private lemma sem_IT (s : ℝ≥0) (x : ℝ) (ω : Ω) : semI B f u s s x ω =
    u s x ω - ha s f x - semD (fun r y => B (u r.toNNReal y ω)) s s x := by
  simp [semI, ha]

private lemma sem_VM (hB : Measurable B) (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (h : Mild B f P F W u) (s : ℝ≥0) : Measurable fun p : ℝ × Ω => semI B f u s s p.1 p.2 := by
  simp only [sem_IT]
  exact ((sem_um h s).sub ((sem_haM hf hfm s).comp measurable_fst)).sub (sem_DM hB h s s)

/-- the terminal case -/
private lemma sem_V (hB : Measurable B) (hBb : ∀ z ∈ Icc (0 : ℝ) 1, |B z| ≤ C) (hf : Continuous f)
    (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (h : Mild B f P F W u) (t : ℝ≥0) (ht : 0 < (t : ℝ)) (y : ℝ) :
    SemI F P W (semH u t y 0 t) (semI B f u t t y) := by
  obtain ⟨Z, hZ, he⟩ := h.eq t y ht
  have hVm : Measurable (semI B f u t t y) :=
    (sem_VM hB hf hfm h t).comp (f := fun ω : Ω => (y, ω)) (measurable_const.prodMk measurable_id)
  have hd : ∀ ω, dr B u t y ω = semD (fun r y => B (u r.toNNReal y ω)) t t y := fun ω => by
    rw [dr, semD, intervalIntegral.integral_of_le t.coe_nonneg, Measure.volume_eq_prod,
      setIntegral_prod]
    · simp only [Measure.restrict_univ]
    · rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
      exact sem_Kg_int (g := fun r y => B (u r.toNNReal y ω)) (sem_gm hB h ω)
        (fun r z => hBb _ (h.mem _ _ _)) t y 0 t le_rfl
  have hZV : Z =ᵐ[P] semI B f u t t y := by
    filter_upwards [he] with ω hω
    rw [sem_IT, ← hd ω, hω]
    simp only [ha, ht.ne', ite_false, heatFlow]
    ring
  exact sem_congr ⟨sem_H_meas' h t y 0 t, hVm.aestronglyMeasurable.congr hZV.symm, hZ,
    fun p ω hp => sem_H_zero hp ω⟩ hZV

omit mΩ in
private lemma sem_cutL {T x s s' : ℝ} (hs : s ≤ s') :
    (fun p ω => if p.1 ≤ s then semH u T x 0 s' p ω else 0) = semH u T x 0 s := by
  funext p ω
  by_cases hp : p.1 ≤ s
  · simp [semH, Set.indicator, hp, hp.trans hs]
  · simp [semH, Set.indicator, hp]

omit mΩ in
private lemma sem_cutR {T x s s' : ℝ} (hs : 0 ≤ s) :
    (fun p ω => if p.1 ≤ s then 0 else semH u T x 0 s' p ω) = semH u T x s s' := by
  funext p ω
  by_cases hp : p.1 ≤ s
  · simp [semH, Set.indicator, hp, not_lt.2 hp]
  · simp [semH, Set.indicator, hp, not_le.1 hp, hs.trans_lt (not_le.1 hp)]

private lemma sem_ne (s : ℝ) : ∀ᵐ p : ℝ × ℝ, p.1 ≠ s :=
  Measure.quasiMeasurePreserving_fst.ae (compl_mem_ae_iff.2 (measure_singleton s))

omit mΩ in
/-- semigroup identity for the noise integrand -/
private lemma sem_Hconv (T x s : ℝ) (hsT : s < T) : ∀ᵐ p : ℝ × ℝ, ∀ ω,
    ∫ y, heatKernel (T - s) (x - y) * semH u s y 0 s p ω = semH u T x 0 s p ω := by
  filter_upwards [sem_ne s] with p hp ω
  by_cases h : p.1 ∈ Ioc 0 s
  · have h1 := hk_conv (s := T - s) (t := s - p.1) (by linarith)
      (by linarith [lt_of_le_of_ne h.2 hp]) x p.2
    rw [show T - s + (s - p.1) = T - p.1 by ring] at h1
    simp only [semH, Set.indicator_of_mem h, one_mul]
    rw [← h1, ← integral_mul_const]
    simp only [mul_assoc]
  · simp [semH, Set.indicator_of_notMem h]

private lemma sem_mid (hB : Measurable B) (hBb : ∀ z ∈ Icc (0 : ℝ) 1, |B z| ≤ C)
    (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (h : Mild B f P F W u)
    (T s : ℝ≥0) (hs : 0 < (s : ℝ))
    (hsT : (s : ℝ) < T) (x : ℝ) : SemI F P W (semH u T x 0 s) (semI B f u T s x) := by
  have := h.prob
  have hC : 0 ≤ C := (abs_nonneg _).trans (hBb 0 (by simp))
  have hT := sem_V hB hBb hf hfm h T (hs.trans hsT) x
  obtain ⟨Z₁, hZ₁m, hZ₁, -⟩ := walsh_cut h.wn hT.hm hT.zm hT.wi s
  rw [sem_cutL hsT.le] at hZ₁
  have h₁ : SemI F P W (semH u T x 0 s) Z₁ :=
    ⟨sem_H_meas' h T x 0 s, hZ₁m.aestronglyMeasurable, hZ₁, fun p ω hp => sem_H_zero hp ω⟩
  have hqm : Measurable fun y => heatKernel (T - s) (x - y) :=
    (hk_cont _).measurable.comp (by fun_prop)
  have hDb : ∀ y ω, |semD (fun r y => B (u r.toNNReal y ω)) s s y| ≤ C * s := fun y ω =>
    sem_D_le hC (fun r z => hBb _ (h.mem _ _ _)) s y s.coe_nonneg
  have hfh : ∀ y, ha s f y ∈ Icc (0 : ℝ) 1 := fun y => ha_mem s.coe_nonneg hf.measurable hfm y
  have hVb : ∀ y ω, |semI B f u s s y ω| ≤ 2 + C * s := fun y ω => by
    rw [sem_IT]
    have h1 := h.mem s y ω
    have h2 := hfh y
    have h3 := abs_le.1 (hDb y ω)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hq : Integrable fun y => heatKernel (T - s) (x - y) := hk_integrable (T - s) x
  have key := sem_avg h.wn hqm hq (fun y => hk_nonneg _ _) (sem_H_meas h s 0 s)
    (fun y p ω => sem_H_nonneg s y 0 s p ω) (sem_VM hB hf hfm h s) hVb
    (fun y => sem_V hB hBb hf hfm h s hs y) h₁ (sem_H_nonneg T x 0 s) (sem_Hconv T x s hsT)
  refine sem_congr key (ae_of_all _ fun ω => ?_)
  have hT0 : (T : ℝ) - s ≠ 0 := (sub_pos.2 hsT).ne'
  have i1 : Integrable fun y => heatKernel (T - s) (x - y) * u s y ω :=
    hq.mul_bdd (c := 1)
      ((sem_um h s).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun y => abs_le.2 ⟨by linarith [(h.mem s y ω).1], (h.mem s y ω).2⟩)
  have i2 : Integrable fun y => heatKernel (T - s) (x - y) * ha s f y :=
    hq.mul_bdd (c := 1) (sem_haM hf hfm s).aestronglyMeasurable
      (ae_of_all _ fun y => abs_le.2 ⟨by linarith [(hfh y).1], (hfh y).2⟩)
  have i3 : Integrable fun y => heatKernel (T - s) (x - y) *
      semD (fun r y => B (u r.toNNReal y ω)) s s y :=
    hq.mul_bdd (c := C * s) ((sem_DM hB h s s).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable (ae_of_all _ fun y => hDb y ω)
  have e2 : ∫ y, heatKernel (T - s) (x - y) * ha s f y = ha T f x := by
    have := ha_comp (sub_pos.2 hsT).le s.coe_nonneg hf.measurable
      (fun y => abs_le.2 ⟨by linarith [(hfm y).1], (hfm y).2⟩) x
    rw [sub_add_cancel] at this
    rw [← this]
    exact (ite_eq_right hT0).symm
  have e3 := sem_D_comp (g := fun r y => B (u r.toNNReal y ω)) hC (sem_gm hB h ω)
    (fun r z => hBb _ (h.mem _ _ _)) T x s hs hsT
  have e4 := integral_sub (i1.sub i2) i3
  have e5 := integral_sub i1 i2
  simp only [Pi.sub_apply] at e4
  simp only [sem_IT, mul_sub]
  have e6 : ha (T - s) (fun y => u s y ω) x = ∫ y, heatKernel (T - s) (x - y) * u s y ω :=
    ite_eq_right hT0
  rw [e4, e5, e2, e3, semI, e6]

private lemma sem_zero (hf : Continuous f) (h : Mild B f P F W u) (T x : ℝ) :
    SemI F P W (semH u T x 0 0) (semI B f u T 0 x) := by
  have h0 : semH u T x 0 0 = fun _ _ => 0 := by funext p ω; simp [semH]
  have hE : SemI F P W (semH u T x 0 0) (fun _ => 0) := by
    refine ⟨sem_H_meas' h T x 0 0, aestronglyMeasurable_const, ?_, fun p ω _ => by rw [h0]⟩
    let E : WalshElementary F := ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, Fin.elim0,
      fun j => j.elim0, fun j => j.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩
    refine ⟨fun _ => E, ?_, ?_⟩
    · simp [h0, E, WalshElementary.toProcess]
    · simp [E, WalshElementary.integral]
  refine sem_congr hE ?_
  have hc : ∀ᵐ ω ∂P, ∀ q : ℚ, u 0 (q : ℝ) ω = f q := ae_all_iff.2 fun q => h.init q
  filter_upwards [hc] with ω hω
  have hu0 : (fun y => u 0 y ω) = f := by
    refine Rat.isDenseEmbedding_coe_real.dense.equalizer ?_ hf (funext hω)
    exact (h.cont ω).comp (Continuous.prodMk continuous_const continuous_id)
  simp [semI, semD, hu0]

private lemma sem_all (hB : Measurable B) (hBb : ∀ z ∈ Icc (0 : ℝ) 1, |B z| ≤ C)
    (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (h : Mild B f P F W u)
    (T s : ℝ≥0) (hT : 0 < (T : ℝ))
    (hsT : (s : ℝ) ≤ T) (x : ℝ) : SemI F P W (semH u T x 0 s) (semI B f u T s x) := by
  rcases s.2.eq_or_lt with h0 | h0
  · obtain rfl : s = 0 := NNReal.coe_eq_zero.1 h0.symm
    exact sem_zero hf h T x
  rcases hsT.eq_or_lt with h1 | h1
  · obtain rfl : s = T := NNReal.coe_injective h1
    exact sem_V hB hBb hf hfm h s h0 x
  · exact sem_mid hB hBb hf hfm h T s h0 h1 x

private lemma sem_inc (hB : Measurable B) (hBb : ∀ z ∈ Icc (0 : ℝ) 1, |B z| ≤ C)
    (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (h : Mild B f P F W u)
    (T s s' : ℝ≥0) (hT : 0 < (T : ℝ))
    (hs : s ≤ s') (hsT : (s' : ℝ) ≤ T) (x : ℝ) :
    SemI F P W (semH u T x s s') (fun ω => semI B f u T s' x ω - semI B f u T s x ω) := by
  have := h.prob
  have hs2 : (s : ℝ) ≤ s' := hs
  have h1 := sem_all hB hBb hf hfm h T s' hT hsT x
  have h2 := sem_all hB hBb hf hfm h T s hT (hs2.trans hsT) x
  obtain ⟨Z₁, hZ₁m, hZ₁, hZ₂⟩ := walsh_cut h.wn h1.hm h1.zm h1.wi s
  rw [sem_cutL hs2] at hZ₁
  rw [sem_cutR s.coe_nonneg] at hZ₂
  have h₁ : SemI F P W (semH u T x 0 s) Z₁ := ⟨h2.hm, hZ₁m.aestronglyMeasurable, hZ₁, h2.h0⟩
  have h₂ : SemI F P W (semH u T x s s') (fun ω => semI B f u T s' x ω - Z₁ ω) :=
    ⟨sem_H_meas' h T x s s', h1.zm.sub hZ₁m.aestronglyMeasurable, hZ₂,
      fun p ω hp => sem_H_zero (hp.trans s.coe_nonneg) ω⟩
  refine sem_congr h₂ ?_
  filter_upwards [sem_unique h.wn h₁ h2] with ω hω
  rw [hω]

private lemma sem_inc_eq (hB : Measurable B) (hBb : ∀ z ∈ Icc (0 : ℝ) 1, |B z| ≤ C)
    (h : Mild B f P F W u) (T s s' : ℝ≥0) (hs : s ≤ s') (hsT : (s' : ℝ) ≤ T) (x : ℝ) (ω : Ω) :
    semI B f u T s' x ω - semI B f u T s x ω =
      ha (T - s') (fun y => u s' y ω) x - ha (T - s) (fun y => u s y ω) x
          - ∫ r in (s : ℝ)..s', ∫ y, heatKernel (T - r) (x - y) * B (u r.toNNReal y ω) := by
  rw [← sem_D_sub (g := fun r y => B (u r.toNNReal y ω)) (sem_gm hB h ω)
    (fun r z => hBb _ (h.mem _ _ _)) T x s s' s.coe_nonneg (NNReal.coe_le_coe.2 hs) hsT]
  simp only [semI]; ring

private theorem sol_of_mild {Ω : Type*} [mΩ : MeasurableSpace Ω] {B f : ℝ → ℝ} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {W : Set (ℝ × ℝ) → Ω → ℝ} {u : ℝ≥0 → ℝ → Ω → ℝ}
    (hB : Measurable B) {C : ℝ} (hBb : ∀ z ∈ Icc (0 : ℝ) 1, |B z| ≤ C) (hf : Continuous f)
    (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (h : Mild B f P F W u) : Sol B f P F u := by
  have hP := h.prob
  refine ⟨h.prob, h.adapted, h.cont, h.mem, h.init, ?_, ?_⟩
  · intro T x s s' hT hs hsT G hG hGb
    lift T to ℝ≥0 using hT.le
    have hGm : Measurable G := hG.mono (F.le s) le_rfl
    have hJ := sem_inc hB hBb hf hfm h T s s' hT hs hsT x
    have h0 := walsh_mean h.wn hJ.hm hJ.zm hJ.wi s (fun p ω hp => sem_H_zero hp ω) hG hGb
    have hJi : Integrable (fun ω => G ω * (semI B f u T s' x ω - semI B f u T s x ω)) P :=
      ((walsh_memLp h.wn hJ.hm hJ.zm hJ.wi).1.integrable one_le_two).bdd_mul (c := 1)
        hGm.aestronglyMeasurable (ae_of_all _ hGb)
    have hgi := fun ω : Ω => sem_Kg_int (g := fun r y => B (u r.toNNReal y ω))
      (sem_gm hB h ω) (fun r z => hBb _ (h.mem _ _ _)) T x s s' hsT
    have hI : Integrable (Function.uncurry fun (ω : Ω) (z : ℝ × ℝ) =>
        heatKernel (T - z.1) (x - z.2) * (G ω * B (u z.1.toNNReal z.2 ω)))
        (P.prod ((volume.restrict (Ioc (s : ℝ) s')).prod volume)) := by
      refine ((sem_K_int T x s s' hsT).comp_snd P).mul_bdd (c := 1 * C) ?_
        (ae_of_all _ fun z => ?_)
      · exact ((hGm.comp measurable_fst).mul
          (hB.comp ((sem_ur h).comp measurable_swap))).aestronglyMeasurable
      · rw [norm_mul]
        exact mul_le_mul (hGb _) (hBb _ (h.mem _ _ _)) (norm_nonneg _) zero_le_one
    have e1 : ∀ ω, G ω * (∫ r in (s : ℝ)..s', ∫ y, heatKernel (T - r) (x - y) *
        B (u r.toNNReal y ω)) = ∫ z, heatKernel (T - z.1) (x - z.2) *
          (G ω * B (u z.1.toNNReal z.2 ω)) ∂((volume.restrict (Ioc (s : ℝ) s')).prod volume) :=
      fun ω => by
        rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hs), ← integral_prod _ (hgi ω),
          ← integral_const_mul]
        simp only [mul_left_comm]
    have e2 : ∀ ω, G ω * (ha (T - s') (fun y => u s' y ω) x - ha (T - s) (fun y => u s y ω) x) =
        G ω * (semI B f u T s' x ω - semI B f u T s x ω) + ∫ z, heatKernel (T - z.1) (x - z.2) *
          (G ω * B (u z.1.toNNReal z.2 ω)) ∂((volume.restrict (Ioc (s : ℝ) s')).prod volume) :=
      fun ω => by rw [← e1 ω, sem_inc_eq hB hBb h T s s' hs hsT x ω]; ring
    have hI1 := hI.integral_prod_left
    have hI2 := hI.integral_prod_right
    simp only [Function.uncurry] at hI1 hI2
    simp only [e2]
    rw [integral_add hJi hI1, h0, zero_add, integral_integral_swap hI,
      integral_prod _ hI2, intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hs)]
    simp only [integral_const_mul]
  · intro T x x' s s' hT hs hsT G hG hGb
    lift T to ℝ≥0 using hT.le
    have hGm : Measurable G := hG.mono (F.le s) le_rfl
    have hJ := sem_inc hB hBb hf hfm h T s s' hT hs hsT x
    have hJ' := sem_inc hB hBb hf hfm h T s s' hT hs hsT x'
    simp only [← sem_inc_eq hB hBb h T s s' hs hsT]
    rw [walsh_cov h.wn hJ.hm hJ.zm hJ'.hm hJ'.zm hJ.wi hJ'.wi s
      (fun p ω hp => sem_H_zero hp ω) (fun p ω hp => sem_H_zero hp ω) hG hGb]
    have hI : Integrable (fun z : (ℝ × ℝ) × Ω => G z.2 *
        (semH u T x s s' z.1 z.2 * semH u T x' s s' z.1 z.2)) (volume.prod P) :=
      (sem_HH h.wn hJ hJ').bdd_mul (c := 1) (hGm.comp measurable_snd).aestronglyMeasurable
        (ae_of_all _ fun z => hGb _)
    rw [Measure.volume_eq_prod, integral_prod _ hI.integral_prod_left,
      intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hs),
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    by_cases hr : r ∈ Ioc (s : ℝ) s'
    · simp only [semH, Set.indicator_of_mem hr, one_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [← sem_noise_sq (h.mem r.toNNReal y ω)]
      ring
    · simp [semH, Set.indicator_of_notMem hr]

end SEM

/-! ### An Itô formula -/

section
private noncomputable def itoP (a b : ℝ≥0) (N k : ℕ) : ℝ≥0 := a + k * ((b - a) / N)
private lemma itoP_zero (a b : ℝ≥0) (N : ℕ) : itoP a b N 0 = a := by simp [itoP]
private lemma itoP_last {a b : ℝ≥0} (hab : a ≤ b) {N : ℕ} (hN : 0 < N) : itoP a b N N = b := by
  have : (N : ℝ≥0) ≠ 0 := by exact_mod_cast hN.ne'
  unfold itoP
  rw [mul_div_cancel₀ _ this]
  exact add_tsub_cancel_of_le hab
private lemma itoP_sub {a b : ℝ≥0} (hab : a ≤ b) (N k : ℕ) :
    (itoP a b N (k + 1) : ℝ) - itoP a b N k = ((b : ℝ) - a) / N := by
  unfold itoP
  push_cast [NNReal.coe_sub hab]
  ring
private lemma itoP_mono (a b : ℝ≥0) (N : ℕ) : Monotone (itoP a b N) := by
  intro k l hkl
  unfold itoP
  gcongr
private lemma itoP_ge (a b : ℝ≥0) (N k : ℕ) : a ≤ itoP a b N k := by
  unfold itoP
  exact le_self_add
private lemma itoP_le {a b : ℝ≥0} (hab : a ≤ b) {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    itoP a b N k ≤ b := (itoP_mono a b N hk).trans (itoP_last hab hN).le
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
/-- `β` is the drift of the increment `Q` after time `t`, up to an error `e` -/
private abbrev itoH (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (t : ℝ≥0) (s s' : ℝ) (Q : Ω → ℝ)
    (β : ℝ → Ω → ℝ) (e : ℝ) : Prop := ∀ G : Ω → ℝ, Measurable[F t] G → (∀ ω, |G ω| ≤ 1) →
  |(∫ ω, G ω * Q ω ∂P) - ∫ r in s..s', ∫ ω, G ω * β r ω ∂P| ≤ e
private lemma ito_scale {Q G : Ω → ℝ} {β : ℝ → Ω → ℝ} {t : ℝ≥0}
    {M e s s' : ℝ} (hM : 0 < M)
    (H : itoH P F t s s' Q β e)
    (hG : Measurable[F t] G) (hGb : ∀ ω, |G ω| ≤ M) :
    |(∫ ω, G ω * Q ω ∂P) - ∫ r in s..s', ∫ ω, G ω * β r ω ∂P| ≤ M * e := by
  have h := H (fun ω => M⁻¹ * G ω) (hG.const_mul _) (fun ω => by
    rw [abs_mul, abs_of_pos (inv_pos.2 hM), inv_mul_le_iff₀ hM]
    simpa using hGb ω)
  simp only [mul_assoc, integral_const_mul, intervalIntegral.integral_const_mul] at h
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hM), inv_mul_le_iff₀ hM] at h
  exact h
private lemma ito_add3 {f g h : Ω → ℝ} (c : ℝ) (hf : Integrable f P) (hg : Integrable g P)
    (hh : Integrable h P) : ∫ ω, (f ω + c * g ω + h ω) ∂P =
      (∫ ω, f ω ∂P) + c * (∫ ω, g ω ∂P) + ∫ ω, h ω ∂P := by
  rw [← integral_const_mul, ← integral_add hf (hg.const_mul c)]
  exact integral_add (hf.add (hg.const_mul c)) hh
private lemma ito_bd {g : ℝ → Ω → ℝ} {G : Ω → ℝ} {c u v : ℝ} (huv : u ≤ v)
    (hG : Integrable G P) (hb : ∀ r ω, |g r ω| ≤ c * G ω) :
    ∫ r in u..v, ∫ ω, g r ω ∂P ≤ (v - u) * (c * ∫ ω, G ω ∂P) := by
  have h : ‖∫ r in u..v, ∫ ω, g r ω ∂P‖ ≤ (c * ∫ ω, G ω ∂P) * |v - u| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (E := ℝ) fun r _ => by
      rw [← integral_const_mul]
      exact norm_integral_le_of_norm_le (hG.const_mul c) (ae_of_all _ (hb r))
  rw [abs_of_nonneg (sub_nonneg.2 huv)] at h
  linarith [(abs_le.1 h).2]
private lemma ito_iis {n : ℕ} {f : Fin n → ℝ → ℝ} {s s' : ℝ}
    (h : ∀ i, IntervalIntegrable (f i) volume s s') :
    IntervalIntegrable (fun r => ∑ i, f i r) volume s s' := by
  have := IntervalIntegrable.sum Finset.univ fun i _ => h i
  convert this using 1
  funext r
  simp
private lemma ito_split {n : ℕ} {G : Ω → ℝ} {f : Fin n → Ω → ℝ} {g : Fin n → Fin n → Ω → ℝ}
    (hf : ∀ i, Integrable (fun ω => G ω * f i ω) P)
    (hg : ∀ i j, Integrable (fun ω => G ω * g i j ω) P) :
    Integrable (fun ω => G ω * (∑ i, f i ω + (1 / 2) * ∑ i, ∑ j, g i j ω)) P ∧
    ∫ ω, G ω * (∑ i, f i ω + (1 / 2) * ∑ i, ∑ j, g i j ω) ∂P =
      ∑ i, ∫ ω, G ω * f i ω ∂P + (1 / 2) * ∑ i, ∑ j, ∫ ω, G ω * g i j ω ∂P := by
  have e : (fun ω => G ω * (∑ i, f i ω + (1 / 2) * ∑ i, ∑ j, g i j ω)) =
      fun ω => ∑ i, G ω * f i ω + (1 / 2) * ∑ i, ∑ j, G ω * g i j ω := by
    funext ω
    simp only [← Finset.mul_sum]
    ring
  have i1 : Integrable (fun ω => ∑ i, G ω * f i ω) P := integrable_finsetSum _ fun i _ => hf i
  have i2 : ∀ i, Integrable (fun ω => ∑ j, G ω * g i j ω) P := fun i =>
    integrable_finsetSum _ fun j _ => hg i j
  have i3 : Integrable (fun ω => ∑ i, ∑ j, G ω * g i j ω) P :=
    integrable_finsetSum _ fun i _ => i2 i
  rw [e]
  refine ⟨i1.add (i3.const_mul _), ?_⟩
  rw [integral_add i1 (i3.const_mul _), integral_const_mul, integral_finsetSum _ fun i _ => hf i,
    integral_finsetSum _ fun i _ => i2 i]
  simp only [integral_finsetSum _ fun j _ => hg _ j]
variable [IsProbabilityMeasure P]
private lemma ito_int {f : Ω → ℝ} {M : ℝ} (hf : Measurable f) (hb : ∀ ω, |f ω| ≤ M) :
    Integrable f P := Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hb)
private lemma ito_abs {f : Ω → ℝ} {M : ℝ} (hb : ∀ ω, |f ω| ≤ M) : |∫ ω, f ω ∂P| ≤ M := by
  have := norm_integral_le_of_norm_le_const (μ := P) (f := f) (ae_of_all _ hb)
  simpa using this
private lemma ito_mul {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x * y| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
private lemma ito_ii {G : ℝ → Ω → ℝ} {C : ℝ} (hG : Measurable (fun p : ℝ × Ω => G p.1 p.2))
    (hb : ∀ r ω, |G r ω| ≤ C) (s s' : ℝ) :
    IntervalIntegrable (fun r => ∫ ω, G r ω ∂P) volume s s' := by
  have h1 : StronglyMeasurable (fun r => ∫ ω, G r ω ∂P) :=
    hG.stronglyMeasurable.integral_prod_right'
  refine (intervalIntegrable_const (c := C)).mono_fun h1.aestronglyMeasurable ?_
  refine ae_of_all _ fun r => ?_
  exact (ito_abs (P := P) (hb r)).trans (le_abs_self C)
/-- one term of the expansion -/
private lemma ito_term {Q G : Ω → ℝ} {φ β : ℝ → Ω → ℝ} {t : ℝ≥0}
    {M C e ε s s' : ℝ} (hss : s ≤ s') (hM : 0 < M) (hC : 0 ≤ C)
    (H : itoH P F t s s' Q β ((s' - s) * e))
    (hG : Measurable[F t] G) (hGb : ∀ ω, |G ω| ≤ 1)
    (hφ : Measurable (fun p : ℝ × Ω => φ p.1 p.2)) (hφs : Measurable[F t] (φ s))
    (hφb : ∀ r ω, |φ r ω| ≤ M) (hβ : Measurable (fun p : ℝ × Ω => β p.1 p.2))
    (hβb : ∀ r ω, |β r ω| ≤ C)
    (hε : ∀ r ∈ Icc s s', ∫ ω, |φ s ω - φ r ω| ∂P ≤ ε) :
    |(∫ ω, G ω * (φ s ω * Q ω) ∂P) - ∫ r in s..s', ∫ ω, G ω * (φ r ω * β r ω) ∂P| ≤
      (s' - s) * (M * e + C * ε) := by
  have h1 := ito_scale hM H (hG.mul hφs) (fun ω => by
    simpa using ito_mul (hGb ω) (hφb s ω))
  simp only [Pi.mul_apply, mul_assoc] at h1
  have hG' : Measurable G := hG.mono (F.le t) le_rfl
  have hφs' : Measurable (φ s) := hφs.mono (F.le t) le_rfl
  have hb1 : ∀ r ω, |G ω * (φ s ω * β r ω)| ≤ 1 * (M * C) := fun r ω =>
    ito_mul (hGb ω) (ito_mul (hφb s ω) (hβb r ω))
  have hb2 : ∀ r ω, |G ω * (φ r ω * β r ω)| ≤ 1 * (M * C) := fun r ω =>
    ito_mul (hGb ω) (ito_mul (hφb r ω) (hβb r ω))
  have hm1 : Measurable (fun p : ℝ × Ω => G p.2 * (φ s p.2 * β p.1 p.2)) := by fun_prop
  have hm2 : Measurable (fun p : ℝ × Ω => G p.2 * (φ p.1 p.2 * β p.1 p.2)) := by fun_prop
  have h2 : |(∫ r in s..s', ∫ ω, G ω * (φ s ω * β r ω) ∂P) -
      ∫ r in s..s', ∫ ω, G ω * (φ r ω * β r ω) ∂P| ≤ (C * ε) * |s' - s| := by
    rw [← intervalIntegral.integral_sub (ito_ii hm1 hb1 s s') (ito_ii hm2 hb2 s s')]
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (E := ℝ) fun r hr => ?_
    rw [uIoc_of_le hss] at hr
    have hr' : r ∈ Icc s s' := ⟨hr.1.le, hr.2⟩
    have hφr : Measurable (φ r) := hφ.comp measurable_prodMk_left
    have hβr : Measurable (β r) := hβ.comp measurable_prodMk_left
    rw [← integral_sub (ito_int (by fun_prop) (hb1 r)) (ito_int (by fun_prop) (hb2 r))]
    have hi : Integrable (fun ω => |φ s ω - φ r ω|) P := by
      refine ito_int (M := M + M) (by fun_prop) fun ω => ?_
      rw [abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hφb _ _) (hφb _ _))
    refine (norm_integral_le_of_norm_le (hi.const_mul C) (ae_of_all _ fun ω => ?_)).trans ?_
    · have : G ω * (φ s ω * β r ω) - G ω * (φ r ω * β r ω) =
        G ω * (β r ω * (φ s ω - φ r ω)) := by ring
      rw [this, Real.norm_eq_abs]
      refine (ito_mul (hGb ω) (ito_mul (hβb r ω) le_rfl)).trans (by simp)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hε r hr') hC
  rw [abs_of_nonneg (sub_nonneg.2 hss)] at h2
  have := abs_sub_le (∫ ω, G ω * (φ s ω * Q ω) ∂P)
    (∫ r in s..s', ∫ ω, G ω * (φ s ω * β r ω) ∂P) (∫ r in s..s', ∫ ω, G ω * (φ r ω * β r ω) ∂P)
  linarith
private lemma ito_rho {ρ : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hρ : Tendsto ρ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun N : ℕ => ρ (T / N)) atTop (𝓝 0) := by
  refine hρ.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat T, ?_⟩)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : (0 : ℝ) < N := by exact_mod_cast hN
  exact div_pos hT this
/-- conditional second moment bound -/
private lemma ito_sq {x : ℝ≥0 → Ω → ℝ} {a b : ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    (hxm : ∀ s, Measurable (x s))
    (hxad : ∀ s, a ≤ s → s ≤ b → Measurable[F s] (x s)) (hxb : ∀ s ω, |x s ω| ≤ C)
    {α γ : ℝ → Ω → ℝ} (hαb : ∀ r ω, |α r ω| ≤ C) (hγb : ∀ r ω, |γ r ω| ≤ C)
    {ρ : ℝ → ℝ} (hρ : Tendsto ρ (𝓝[>] 0) (𝓝 0))
    (h1 : ∀ s s' : ℝ≥0, a ≤ s → s ≤ s' → s' ≤ b → itoH P F s s s' (fun ω => x s' ω - x s ω) α
      (((s' : ℝ) - s) * ρ ((s' : ℝ) - s)))
    (h2 : ∀ s s' : ℝ≥0, a ≤ s → s ≤ s' → s' ≤ b → itoH P F s s s'
      (fun ω => (x s' ω - x s ω) * (x s' ω - x s ω)) γ (((s' : ℝ) - s) * ρ ((s' : ℝ) - s)))
    {s s' : ℝ≥0} (hs : a ≤ s) (hss : s ≤ s') (hs' : s' ≤ b) {G : Ω → ℝ} (hG : Measurable[F s] G)
    (hG0 : ∀ ω, 0 ≤ G ω) {M : ℝ} (hGb : ∀ ω, G ω ≤ M) :
    ∫ ω, G ω * (x s' ω - x s ω) ^ 2 ∂P ≤ ((s' : ℝ) - s) * (C + 4 * C * C) * ∫ ω, G ω ∂P := by
  have hG' : Measurable G := hG.mono (F.le s) le_rfl
  have hMp : 0 < |M| + 1 := by positivity
  have hGb' : ∀ ω, |G ω| ≤ |M| + 1 := fun ω => by
    rw [abs_of_nonneg (hG0 ω)]
    linarith [hGb ω, le_abs_self M]
  have hGi : Integrable G P := ito_int hG' hGb'
  rcases hss.eq_or_lt with rfl | hlt
  · simp
  set M' := |M| + 1 with hM'
  set g := ∫ ω, G ω ∂P with hg
  have key : ∀ N : ℕ, 0 < N → ∫ ω, G ω * (x s' ω - x s ω) ^ 2 ∂P ≤
      ((s' : ℝ) - s) * ((C + 4 * C * C) * g +
        (M' + 2 * (M' * (2 * C + 1))) * ρ (((s' : ℝ) - s) / N)) := by
    intro N hN
    set h := ((s' : ℝ) - s) / N with hh
    have hNh : (N : ℝ) * h = (s' : ℝ) - s := by
      have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      rw [hh]
      field_simp
    have ind : ∀ k ≤ N, ∫ ω, G ω * (x (itoP s s' N k) ω - x s ω) ^ 2 ∂P ≤
        (k * h) * ((C + 4 * C * C) * g + (M' + 2 * (M' * (2 * C + 1))) * ρ h) := by
      intro k
      induction k with
      | zero => intro _; simp [itoP_zero]
      | succ k ih =>
        intro hk
        have ih := ih (Nat.le_of_succ_le hk)
        have e1 := itoP_sub hss N k
        have m1 := itoP_mono s s' N (Nat.le_succ k)
        have l1 := itoP_le hss hN hk
        have g1 := itoP_ge s s' N k
        generalize itoP s s' N k = p at *
        generalize itoP s s' N (k + 1) = p' at *
        rw [← hh] at e1
        have hpb := (m1.trans l1).trans hs'
        have m1' : (p : ℝ) ≤ p' := by exact_mod_cast m1
        have hGp : Measurable[F p] G := hG.mono (F.mono g1) le_rfl
        have hDp : Measurable[F p] (fun ω => x p ω - x s ω) :=
          (hxad p (hs.trans g1) hpb).sub ((hxad s hs (hss.trans hs')).mono (F.mono g1) le_rfl)
        have hDb : ∀ ω, |x p ω - x s ω| ≤ 2 * C := fun ω =>
          (abs_sub _ _).trans (by linarith [hxb p ω, hxb s ω])
        have hEb : ∀ ω, |x p' ω - x p ω| ≤ 2 * C := fun ω =>
          (abs_sub _ _).trans (by linarith [hxb p ω, hxb p' ω])
        have t2 := ito_scale hMp (h2 p p' (hs.trans g1) m1 (l1.trans hs')) hGp hGb'
        have t1 := ito_scale (M := M' * (2 * C + 1)) (by positivity)
          (h1 p p' (hs.trans g1) m1 (l1.trans hs')) (hGp.mul hDp)
          (fun ω => ito_mul (hGb' ω) ((hDb ω).trans (by linarith)))
        rw [e1] at t1 t2
        have b2 : ∫ r in (p : ℝ)..p', ∫ ω, G ω * γ r ω ∂P ≤ ((p' : ℝ) - p) * (C * g) :=
          ito_bd m1' hGi fun r ω => by
            have := mul_le_mul_of_nonneg_left (hγb r ω) (hG0 ω)
            rw [abs_mul, abs_of_nonneg (hG0 ω)]
            linarith
        have b1 : ∫ r in (p : ℝ)..p', ∫ ω, (G * fun ω => x p ω - x s ω) ω * α r ω ∂P ≤
            ((p' : ℝ) - p) * ((2 * C * C) * g) :=
          ito_bd m1' hGi fun r ω => by
            have := mul_le_mul_of_nonneg_left (ito_mul (hDb ω) (hαb r ω)) (hG0 ω)
            rw [Pi.mul_apply, mul_assoc, abs_mul, abs_of_nonneg (hG0 ω)]
            linarith
        rw [e1] at b1 b2
        have hx1 := hxm p
        have hx2 := hxm p'
        have hx3 := hxm s
        have i1 : Integrable (fun ω => G ω * (x p ω - x s ω) ^ 2) P :=
          ito_int (M := M' * ((2 * C) * (2 * C))) (by fun_prop) fun ω => by
            rw [pow_two]
            exact ito_mul (hGb' ω) (ito_mul (hDb ω) (hDb ω))
        have i2 : Integrable (fun ω => G ω * ((x p' ω - x p ω) * (x p' ω - x p ω))) P :=
          ito_int (M := M' * ((2 * C) * (2 * C))) (by fun_prop) fun ω =>
            ito_mul (hGb' ω) (ito_mul (hEb ω) (hEb ω))
        have i3 : Integrable
            (fun ω => (G * fun ω => x p ω - x s ω) ω * (x p' ω - x p ω)) P :=
          ito_int (M := (M' * (2 * C)) * (2 * C))
            ((hG'.mul (hx1.sub hx3)).mul (hx2.sub hx1)) fun ω =>
            ito_mul (ito_mul (hGb' ω) (hDb ω)) (hEb ω)
        have split : ∫ ω, G ω * (x p' ω - x s ω) ^ 2 ∂P =
            (∫ ω, G ω * (x p ω - x s ω) ^ 2 ∂P) +
            2 * (∫ ω, (G * fun ω => x p ω - x s ω) ω * (x p' ω - x p ω) ∂P) +
            ∫ ω, G ω * ((x p' ω - x p ω) * (x p' ω - x p ω)) ∂P := by
          rw [← ito_add3 2 i1 i3 i2]
          refine integral_congr_ae (ae_of_all _ fun ω => ?_)
          simp only [Pi.mul_apply]
          ring
        rw [split]
        push_cast
        have t1 := (abs_le.1 t1).2
        have t2 := (abs_le.1 t2).2
        linarith
    have := ind N le_rfl
    rwa [itoP_last hss hN, hNh] at this
  have hpos : (0 : ℝ) < (s' : ℝ) - s := sub_pos.2 (by exact_mod_cast hlt)
  have lim : Tendsto (fun N : ℕ => ((s' : ℝ) - s) * ((C + 4 * C * C) * g +
        (M' + 2 * (M' * (2 * C + 1))) * ρ (((s' : ℝ) - s) / N))) atTop
      (𝓝 (((s' : ℝ) - s) * ((C + 4 * C * C) * g +
        (M' + 2 * (M' * (2 * C + 1))) * 0))) :=
    (((ito_rho hpos hρ).const_mul _).const_add _).const_mul _
  have := ge_of_tendsto lim ((eventually_gt_atTop 0).mono key)
  linarith
/-- second moment of the quadratic sums -/
private lemma ito_S {d : ℕ → Ω → ℝ} {N : ℕ} {D q : ℝ} (hD : 0 ≤ D) (hq : 0 ≤ q)
    (hdm : ∀ k, Measurable (d k)) (hd0 : ∀ k ω, 0 ≤ d k ω) (hdb : ∀ k ω, d k ω ≤ D)
    (h1 : ∀ k < N, ∫ ω, d k ω ∂P ≤ q)
    (h2 : ∀ k < N, ∫ ω, (∑ l ∈ Finset.range k, d l ω) * d k ω ∂P ≤
      q * ∫ ω, ∑ l ∈ Finset.range k, d l ω ∂P) :
    ∫ ω, (∑ l ∈ Finset.range N, d l ω) ^ 2 ∂P ≤ 2 * (N * q) ^ 2 + D * (N * q) := by
  have hSm : ∀ m, Measurable (fun ω => ∑ l ∈ Finset.range m, d l ω) := fun m =>
    Finset.measurable_fun_sum _ fun k _ => hdm k
  have hS0 : ∀ m ω, 0 ≤ ∑ l ∈ Finset.range m, d l ω := fun m ω =>
    Finset.sum_nonneg fun k _ => hd0 k ω
  have hSb : ∀ m ω, |∑ l ∈ Finset.range m, d l ω| ≤ m * D := fun m ω => by
    rw [abs_of_nonneg (hS0 m ω)]
    refine (Finset.sum_le_sum fun k _ => hdb k ω).trans (by simp)
  have hdb' : ∀ k ω, |d k ω| ≤ D := fun k ω => by
    rw [abs_of_nonneg (hd0 k ω)]
    exact hdb k ω
  have ind : ∀ m ≤ N, (∫ ω, ∑ l ∈ Finset.range m, d l ω ∂P ≤ m * q) ∧
      ∫ ω, (∑ l ∈ Finset.range m, d l ω) ^ 2 ∂P ≤ m * (2 * q * (N * q) + D * q) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hm)
      have hmN : (m : ℝ) ≤ N := by exact_mod_cast Nat.le_of_succ_le hm
      have a1 := h1 m hm
      have a2 := h2 m hm
      have i1 := ito_int (P := P) (hSm m) (hSb m)
      have i2 := ito_int (P := P) (hdm m) (hdb' m)
      have i3 : Integrable (fun ω => (∑ l ∈ Finset.range m, d l ω) * d m ω) P :=
        ito_int ((hSm m).mul (hdm m)) fun ω => ito_mul (hSb m ω) (hdb' m ω)
      have i4 : Integrable (fun ω => (∑ l ∈ Finset.range m, d l ω) ^ 2) P :=
        ito_int (M := (m * D) * (m * D)) ((hSm m).pow_const 2) fun ω => by
          rw [pow_two]
          exact ito_mul (hSb m ω) (hSb m ω)
      have i5 : Integrable (fun ω => (∑ l ∈ Finset.range (m + 1), d l ω) ^ 2) P :=
        ito_int (M := (((m + 1 : ℕ) : ℝ) * D) * (((m + 1 : ℕ) : ℝ) * D))
          ((hSm (m + 1)).pow_const 2) fun ω => by
          rw [pow_two]
          exact ito_mul (hSb _ ω) (hSb _ ω)
      constructor
      · simp only [Finset.sum_range_succ]
        rw [integral_add i1 i2]
        push_cast
        linarith
      · have le : ∫ ω, (∑ l ∈ Finset.range (m + 1), d l ω) ^ 2 ∂P ≤
            ∫ ω, ((∑ l ∈ Finset.range m, d l ω) ^ 2 +
              2 * ((∑ l ∈ Finset.range m, d l ω) * d m ω) + D * d m ω) ∂P := by
          refine integral_mono i5 ((i4.add (i3.const_mul 2)).add (i2.const_mul D)) fun ω => ?_
          simp only [Finset.sum_range_succ]
          nlinarith [mul_le_mul_of_nonneg_right (hdb m ω) (hd0 m ω)]
        have eq : ∫ ω, ((∑ l ∈ Finset.range m, d l ω) ^ 2 +
              2 * ((∑ l ∈ Finset.range m, d l ω) * d m ω) + D * d m ω) ∂P =
            (∫ ω, (∑ l ∈ Finset.range m, d l ω) ^ 2 ∂P) +
              2 * (∫ ω, (∑ l ∈ Finset.range m, d l ω) * d m ω ∂P) + D * ∫ ω, d m ω ∂P := by
          rw [← integral_const_mul, ← integral_const_mul, ← integral_add i4 (i3.const_mul 2)]
          exact integral_add (i4.add (i3.const_mul 2)) (i2.const_mul D)
        have b1 : q * (∫ ω, ∑ l ∈ Finset.range m, d l ω ∂P) ≤ q * (N * q) :=
          mul_le_mul_of_nonneg_left
            (ih1.trans (mul_le_mul_of_nonneg_right hmN hq)) hq
        have b2 := mul_le_mul_of_nonneg_left a1 hD
        push_cast
        linarith
  refine (ind N le_rfl).2.trans (le_of_eq ?_)
  ring
/-- third-order sums vanish -/
private lemma ito_cube {x : ℝ≥0 → Ω → ℝ} {a b : ℝ≥0} (hab : a < b)
    {C : ℝ} (hC : 0 ≤ C) (hxm : ∀ s, Measurable (x s)) (hxc : ∀ ω, Continuous (fun s => x s ω))
    (hxad : ∀ s, a ≤ s → s ≤ b → Measurable[F s] (x s)) (hxb : ∀ s ω, |x s ω| ≤ C) {A : ℝ}
    (hA : 0 ≤ A)
    (hsq : ∀ s s' : ℝ≥0, a ≤ s → s ≤ s' → s' ≤ b → ∀ G : Ω → ℝ, Measurable[F s] G →
      (∀ ω, 0 ≤ G ω) → ∀ M : ℝ, (∀ ω, G ω ≤ M) →
      ∫ ω, G ω * (x s' ω - x s ω) ^ 2 ∂P ≤ ((s' : ℝ) - s) * A * ∫ ω, G ω ∂P) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      ∫ ω, |x (itoP a b N (k + 1)) ω - x (itoP a b N k) ω| ^ 3 ∂P) atTop (𝓝 0) := by
  have hT : (0 : ℝ) < (b : ℝ) - a := sub_pos.2 (by exact_mod_cast hab)
  set T := (b : ℝ) - a with hTd
  set δ : ℕ → ℕ → Ω → ℝ := fun N k ω => x (itoP a b N (k + 1)) ω - x (itoP a b N k) ω with hδ
  have hδm : ∀ N k, Measurable (δ N k) := fun N k => (hxm _).sub (hxm _)
  have hδb : ∀ N k ω, |δ N k ω| ≤ 2 * C := fun N k ω =>
    (abs_sub _ _).trans (by linarith [hxb (itoP a b N (k + 1)) ω, hxb (itoP a b N k) ω])
  have hδb2 : ∀ N k ω, δ N k ω ^ 2 ≤ (2 * C) * (2 * C) := fun N k ω => by
    rw [← sq_abs, pow_two]
    exact mul_le_mul (hδb N k ω) (hδb N k ω) (abs_nonneg _) (by linarith)
  set S : ℕ → Ω → ℝ := fun N ω => ∑ k ∈ Finset.range N, δ N k ω ^ 2 with hS
  set V : ℕ → Ω → ℝ := fun N ω => ∑ k ∈ Finset.range N, |δ N k ω| ^ 3 with hV
  have hSm : ∀ N, Measurable (S N) := fun N =>
    Finset.measurable_fun_sum _ fun k _ => (hδm N k).pow_const 2
  have hVm : ∀ N, Measurable (V N) := fun N =>
    Finset.measurable_fun_sum _ fun k _ => (hδm N k).abs.pow_const 3
  have hS0 : ∀ N ω, 0 ≤ S N ω := fun N ω => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hV0 : ∀ N ω, 0 ≤ V N ω := fun N ω => Finset.sum_nonneg fun k _ => by positivity
  have hVS : ∀ N ω c, (∀ k < N, |δ N k ω| ≤ c) → V N ω ≤ c * S N ω := fun N ω c hc => by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have := mul_le_mul_of_nonneg_right (hc k (Finset.mem_range.1 hk)) (sq_nonneg (δ N k ω))
    calc |δ N k ω| ^ 3 = |δ N k ω| * |δ N k ω| ^ 2 := by ring
      _ = |δ N k ω| * δ N k ω ^ 2 := by rw [sq_abs]
      _ ≤ _ := this
  set Z : ℕ → Ω → ℝ := fun N ω => V N ω / (1 + S N ω) with hZ
  have hZm : ∀ N, Measurable (Z N) := fun N => (hVm N).div ((hSm N).const_add 1)
  have hZ0 : ∀ N ω, 0 ≤ Z N ω := fun N ω => div_nonneg (hV0 N ω) (by linarith [hS0 N ω])
  have hZb : ∀ N ω c, 0 ≤ c → (∀ k < N, |δ N k ω| ≤ c) → Z N ω ≤ c := fun N ω c hc0 hc => by
    rw [hZ]
    refine (div_le_iff₀ (by linarith [hS0 N ω])).2 ?_
    linarith [hVS N ω c hc]
  set B := 2 * (T * A) ^ 2 + (2 * C) * (2 * C) * (T * A) with hB
  have hB0 : 0 ≤ B := by positivity
  have hS2 : ∀ N, 0 < N → ∫ ω, S N ω ^ 2 ∂P ≤ B := by
    intro N hN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hq : (N : ℝ) * (T / N * A) = T * A := by field_simp
    have st : ∀ k < N, ∀ G : Ω → ℝ, Measurable[F (itoP a b N k)] G → (∀ ω, 0 ≤ G ω) →
        ∀ M : ℝ, (∀ ω, G ω ≤ M) → ∫ ω, G ω * δ N k ω ^ 2 ∂P ≤ T / N * A * ∫ ω, G ω ∂P := by
      intro k hk G hG hG0 M hM
      have := hsq _ _ (itoP_ge a b N k) (itoP_mono a b N (Nat.le_succ k))
        (itoP_le hab.le hN hk) G hG hG0 M hM
      rwa [itoP_sub hab.le] at this
    have := ito_S (P := P) (d := fun k ω => δ N k ω ^ 2) (N := N) (D := (2 * C) * (2 * C))
      (q := T / N * A) (by positivity) (by positivity) (fun k => (hδm N k).pow_const 2)
      (fun k ω => sq_nonneg _) (hδb2 N) (fun k hk => by
        have := st k hk (fun _ => 1) measurable_const (fun _ => zero_le_one) 1 (fun _ => le_rfl)
        simpa using this) (fun k hk => by
        refine st k hk _ ?_ (fun ω => Finset.sum_nonneg fun l _ => sq_nonneg _)
          (∑ l ∈ Finset.range k, (2 * C) * (2 * C))
          (fun ω => Finset.sum_le_sum fun l _ => hδb2 N l ω)
        refine Finset.measurable_fun_sum _ fun l hl => ?_
        have hl := Finset.mem_range.1 hl
        have ad : ∀ j ≤ k, Measurable[F (itoP a b N k)] (x (itoP a b N j)) := fun j hj =>
          (hxad _ (itoP_ge a b N j) (itoP_le hab.le hN (hj.trans hk.le))).mono
            (F.mono (itoP_mono a b N hj)) le_rfl
        exact ((ad (l + 1) hl).sub (ad l hl.le)).pow_const 2)
    rwa [hq] at this
  have hZl : Tendsto (fun N => ∫ ω, Z N ω ^ 2 ∂P) atTop (𝓝 0) := by
    have : Tendsto (fun N => ∫ ω, Z N ω ^ 2 ∂P) atTop (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (2 * C) * (2 * C))
        (fun N => ((hZm N).pow_const 2).aestronglyMeasurable) (integrable_const _)
        (fun N => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
      · have h2 := hZb N ω (2 * C) (by linarith) (fun k _ => hδb N k ω)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
        exact mul_le_mul h2 h2 (hZ0 N ω) (by linarith)
      · have hz : Tendsto (fun N => Z N ω) atTop (𝓝 0) := by
          have hu := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous
            (hxc ω).continuousOn
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨η, hη, h⟩ := Metric.uniformContinuousOn_iff.1 hu (ε / 2) (by linarith)
          have h3 : ∀ᶠ N : ℕ in atTop, T / N < η :=
            (tendsto_const_div_atTop_nhds_zero_nat T).eventually_lt_const hη
          obtain ⟨N0, hN0⟩ := (h3.and (eventually_gt_atTop 0)).exists_forall_of_atTop
          refine ⟨N0, fun N hN => ?_⟩
          obtain ⟨h4, h5⟩ := hN0 N hN
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (hZ0 N ω)]
          refine (hZb N ω (ε / 2) (by linarith) fun k hk => ?_).trans_lt (by linarith)
          have := h (itoP a b N (k + 1)) ⟨itoP_ge a b N _, itoP_le hab.le h5 hk⟩ (itoP a b N k)
            ⟨itoP_ge a b N _, itoP_le hab.le h5 hk.le⟩ (by
              rw [NNReal.dist_eq, itoP_sub hab.le, abs_of_nonneg (by positivity)]
              exact h4)
          rw [Real.dist_eq] at this
          exact this.le
        simpa using hz.pow 2
    simpa using this
  have hsum : ∀ N, ∑ k ∈ Finset.range N,
      ∫ ω, |x (itoP a b N (k + 1)) ω - x (itoP a b N k) ω| ^ 3 ∂P = ∫ ω, V N ω ∂P := fun N => by
    rw [hV, integral_finsetSum]
    intro k _
    refine ito_int (M := (2 * C) ^ 3) ((hδm N k).abs.pow_const 3) fun ω => ?_
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hδb N k ω) 3
  simp only [hsum]
  have hle : ∀ N, 0 < N → ∀ η : ℝ, 0 < η →
      ∫ ω, V N ω ∂P ≤ η⁻¹ * (∫ ω, Z N ω ^ 2 ∂P) + η * (1 + B) := by
    intro N hN η hη
    have hSb : ∀ ω, S N ω ≤ N * ((2 * C) * (2 * C)) := fun ω =>
      (Finset.sum_le_sum fun k _ => hδb2 N k ω).trans (by simp)
    have i1 : Integrable (fun ω => Z N ω ^ 2) P :=
      ito_int (M := (2 * C) ^ 2) ((hZm N).pow_const 2) fun ω => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hZ0 N ω)
          (hZb N ω (2 * C) (by linarith) (fun k _ => hδb N k ω)) 2
    have i2 : Integrable (fun ω => S N ω ^ 2) P :=
      ito_int (M := (N * ((2 * C) * (2 * C))) ^ 2) ((hSm N).pow_const 2) fun ω => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hS0 N ω) (hSb ω) 2
    have i3 : Integrable (V N) P :=
      ito_int (M := 2 * C * (N * ((2 * C) * (2 * C)))) (hVm N) fun ω => by
        rw [abs_of_nonneg (hV0 N ω)]
        exact (hVS N ω (2 * C) (fun k _ => hδb N k ω)).trans
          (mul_le_mul_of_nonneg_left (hSb ω) (by linarith))
    have h1 : ∫ ω, V N ω ∂P ≤ ∫ ω, (η + η⁻¹ * Z N ω ^ 2 + η * S N ω ^ 2) ∂P := by
      refine integral_mono i3 (((integrable_const η).add (i1.const_mul _)).add (i2.const_mul η))
        fun ω => ?_
      have hs := hS0 N ω
      have e : V N ω = Z N ω * (1 + S N ω) := by
        rw [hZ]
        field_simp
      have e2 : η⁻¹ * Z N ω ^ 2 = η * (η⁻¹ * Z N ω) ^ 2 := by field_simp
      have e3 : V N ω = η * ((η⁻¹ * Z N ω) * (1 + S N ω)) := by
        rw [e]
        field_simp
      simp only
      rw [e2, e3]
      generalize η⁻¹ * Z N ω = z
      generalize S N ω = t
      have : z * (1 + t) ≤ 1 + z ^ 2 + t ^ 2 := by
        nlinarith [sq_nonneg (z - 1 - t), sq_nonneg (1 - t)]
      nlinarith
    rw [ito_add3 η⁻¹ (integrable_const η) i1 (i2.const_mul η), integral_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (hS2 N hN) hη.le
    simp only [integral_const, probReal_univ, one_smul] at h1
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η := ε / (2 * (2 + B)) with hηd
  have hη : 0 < η := by positivity
  have h3 : ∀ᶠ N in atTop, η⁻¹ * (∫ ω, Z N ω ^ 2 ∂P) < η := by
    have := hZl.const_mul η⁻¹
    rw [mul_zero] at this
    exact this.eventually_lt_const hη
  obtain ⟨N0, hN0⟩ := (h3.and (eventually_gt_atTop 0)).exists_forall_of_atTop
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨h4, h5⟩ := hN0 N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (hV0 N))]
  have h6 : η * (2 + B) = ε / 2 := by
    rw [hηd]
    field_simp
  linarith [hle N h5 η hη]
/-- uniform `L¹` continuity -/
private lemma ito_uc {φ : ℝ → Ω → ℝ} {M : ℝ} (hφ : ∀ r, Measurable (φ r))
    (hφb : ∀ r ω, |φ r ω| ≤ M) (hφc : ∀ ω, Continuous (fun r => φ r ω)) (a b : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, |s - r| < δ →
      ∫ ω, |φ s ω - φ r ω| ∂P ≤ ε := by
  have hc : Continuous (fun p : ℝ × ℝ => ∫ ω, |φ p.1 ω - φ p.2 ω| ∂P) := by
    refine continuous_of_dominated (bound := fun _ => M + M) (fun p => ?_) (fun p => ?_)
      (integrable_const _) (ae_of_all _ fun ω => ?_)
    · exact ((hφ p.1).sub (hφ p.2)).abs.aestronglyMeasurable
    · refine ae_of_all _ fun ω => ?_
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hφb _ _) (hφb _ _))
    · exact (((hφc ω).comp continuous_fst).sub ((hφc ω).comp continuous_snd)).abs
  have hu := ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_Icc (a := a) (b := b))).uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  refine ⟨δ, hδ, fun s hs r hr hsr => ?_⟩
  have := h (s, r) ⟨hs, hr⟩ (s, s) ⟨hs, hs⟩ (by
    rw [Prod.dist_eq]
    simpa [Real.dist_eq, abs_sub_comm r s] using hsr)
  rw [Real.dist_eq] at this
  simp only [sub_self, abs_zero, integral_zero, sub_zero] at this
  exact (le_abs_self _).trans this.le
private lemma ito_uc' {φ : ℝ → Ω → ℝ} {M : ℝ} (hφ : ∀ r, Measurable (φ r))
    (hφb : ∀ r ω, |φ r ω| ≤ M) (hφc : ∀ ω, Continuous (fun r => φ r ω)) {a b : ℝ≥0}
    (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ k < N,
      ∀ r ∈ Icc (itoP a b N k : ℝ) (itoP a b N (k + 1)),
        ∫ ω, |φ (itoP a b N k) ω - φ r ω| ∂P ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := ito_uc (P := P) hφ hφb hφc a b hε
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat ((b : ℝ) - a)).eventually_lt_const hδ,
    eventually_gt_atTop 0] with N h1 h2 k hk r hr
  have g1 : (a : ℝ) ≤ itoP a b N k := by exact_mod_cast itoP_ge a b N k
  have g2 : (itoP a b N (k + 1) : ℝ) ≤ b := by exact_mod_cast itoP_le hab h2 hk
  have g3 := itoP_sub hab N k
  refine h _ ⟨g1, by linarith [hr.1, hr.2]⟩ r ⟨by linarith [hr.1], by linarith [hr.2]⟩ ?_
  rw [abs_sub_comm, abs_of_nonneg (by linarith [hr.1])]
  linarith [hr.2]
section
variable {n : ℕ} {C K : ℝ} (hC : 0 ≤ C) {α : ℝ → Fin n → Ω → ℝ} {γ : ℝ → Fin n → Fin n → Ω → ℝ}
  (hαm : ∀ i, Measurable (fun p : ℝ × Ω => α p.1 i p.2))
  (hγm : ∀ i j, Measurable (fun p : ℝ × Ω => γ p.1 i j p.2))
  (hαb : ∀ r i ω, |α r i ω| ≤ C) (hγb : ∀ r i j ω, |γ r i j ω| ≤ C)
  {Φ : (Fin n → ℝ) → ℝ} {Φ1 : Fin n → (Fin n → ℝ) → ℝ} {Φ2 : Fin n → Fin n → (Fin n → ℝ) → ℝ}
  (hΦ : Continuous Φ) (hΦ1 : ∀ i, Continuous (Φ1 i)) (hΦ2 : ∀ i j, Continuous (Φ2 i j))
  (hT : ∀ x h : Fin n → ℝ, (∀ i, |x i| ≤ C) → (∀ i, |x i + h i| ≤ C) →
    |Φ (x + h) - Φ x - ∑ i, Φ1 i x * h i - (1 / 2) * ∑ i, ∑ j, Φ2 i j x * (h i * h j)| ≤
      K * ∑ i, |h i| ^ 3)
  {G : Ω → ℝ} (hGb : ∀ ω, |G ω| ≤ 1)
include hC hαm hγm hαb hγb hΦ hΦ1 hΦ2 hT hGb
private lemma ito_step {t : ℝ≥0} {X : ℝ → Fin n → Ω → ℝ} {s s' M e ε : ℝ} (hss : s ≤ s')
    (hM : 0 < M) (hXm : ∀ i, Measurable (fun p : ℝ × Ω => X p.1 i p.2))
    (hXs : ∀ i, Measurable[F t] (X s i)) (hXb : ∀ r i ω, |X r i ω| ≤ C)
    (h1 : ∀ i, itoH P F t s s' (fun ω => X s' i ω - X s i ω) (fun r => α r i) ((s' - s) * e))
    (h2 : ∀ i j, itoH P F t s s' (fun ω => (X s' i ω - X s i ω) * (X s' j ω - X s j ω))
      (fun r => γ r i j) ((s' - s) * e))
    (hb0 : ∀ r ω, |Φ (fun k => X r k ω)| ≤ M)
    (hb1 : ∀ i r ω, |Φ1 i (fun k => X r k ω)| ≤ M)
    (hb2 : ∀ i j r ω, |Φ2 i j (fun k => X r k ω)| ≤ M)
    (hε1 : ∀ i, ∀ r ∈ Icc s s',
      ∫ ω, |Φ1 i (fun k => X s k ω) - Φ1 i (fun k => X r k ω)| ∂P ≤ ε)
    (hε2 : ∀ i j, ∀ r ∈ Icc s s',
      ∫ ω, |Φ2 i j (fun k => X s k ω) - Φ2 i j (fun k => X r k ω)| ∂P ≤ ε)
    (hG : Measurable[F t] G) :
    |((∫ ω, G ω * Φ (fun i => X s' i ω) ∂P) - ∫ ω, G ω * Φ (fun i => X s i ω) ∂P) -
      ∫ r in s..s', ∫ ω, G ω * (∑ i, Φ1 i (fun k => X r k ω) * α r i ω +
        (1 / 2) * ∑ i, ∑ j, Φ2 i j (fun k => X r k ω) * γ r i j ω) ∂P| ≤
      |K| * ∑ i, ∫ ω, |X s' i ω - X s i ω| ^ 3 ∂P +
        (n + n * n) * ((s' - s) * (M * e + C * ε)) := by
  have hXs' : ∀ r, Measurable (fun ω => fun k => X r k ω) := fun r =>
    Measurable.of_eval fun k => (hXm k).comp measurable_prodMk_left
  have hXj : Measurable (fun p : ℝ × Ω => fun k => X p.1 k p.2) :=
    Measurable.of_eval fun k => hXm k
  have hXt : Measurable[F t] (fun ω => fun k => X s k ω) :=
    @Measurable.of_eval _ _ _ (F t) _ _ fun k => hXs k
  have hG' : Measurable G := hG.mono (F.le t) le_rfl
  have hXi : ∀ r i, Measurable (X r i) := fun r i => (hXm i).comp measurable_prodMk_left
  have hDm : ∀ i, Measurable (fun ω => X s' i ω - X s i ω) := fun i => (hXi _ i).sub (hXi _ i)
  have hDb : ∀ i ω, |X s' i ω - X s i ω| ≤ 2 * C := fun i ω =>
    (abs_sub _ _).trans (by linarith [hXb s i ω, hXb s' i ω])
  have t1 := fun i => ito_term (P := P) hss hM hC (h1 i) hG hGb ((hΦ1 i).measurable.comp hXj)
    ((hΦ1 i).measurable.comp hXt) (hb1 i) (hαm i) (fun r ω => hαb r i ω) (hε1 i)
  have t2 := fun i j => ito_term (P := P) hss hM hC (h2 i j) hG hGb
    ((hΦ2 i j).measurable.comp hXj) ((hΦ2 i j).measurable.comp hXt) (hb2 i j) (hγm i j)
    (fun r ω => hγb r i j ω) (hε2 i j)
  have p1 : ∀ r i, Measurable (fun ω => Φ1 i (fun k => X r k ω)) := fun r i =>
    (hΦ1 i).measurable.comp (hXs' r)
  have p2 : ∀ r i j, Measurable (fun ω => Φ2 i j (fun k => X r k ω)) := fun r i j =>
    (hΦ2 i j).measurable.comp (hXs' r)
  have eJ : ∫ r in s..s', ∫ ω, G ω * (∑ i, Φ1 i (fun k => X r k ω) * α r i ω +
        (1 / 2) * ∑ i, ∑ j, Φ2 i j (fun k => X r k ω) * γ r i j ω) ∂P =
      ∑ i, (∫ r in s..s', ∫ ω, G ω * (Φ1 i (fun k => X r k ω) * α r i ω) ∂P) + (1 / 2) *
        ∑ i, ∑ j, ∫ r in s..s', ∫ ω, G ω * (Φ2 i j (fun k => X r k ω) * γ r i j ω) ∂P := by
    have k1 : ∀ i, IntervalIntegrable
        (fun r => ∫ ω, G ω * (Φ1 i (fun k => X r k ω) * α r i ω) ∂P) volume s s' := fun i =>
      ito_ii (C := 1 * (M * C)) ((hG'.comp measurable_snd).mul
        (((hΦ1 i).measurable.comp hXj).mul (hαm i)))
        (fun r ω => ito_mul (hGb ω) (ito_mul (hb1 i r ω) (hαb r i ω))) s s'
    have k2 : ∀ i j, IntervalIntegrable
        (fun r => ∫ ω, G ω * (Φ2 i j (fun k => X r k ω) * γ r i j ω) ∂P) volume s s' := fun i j =>
      ito_ii (C := 1 * (M * C)) ((hG'.comp measurable_snd).mul
        (((hΦ2 i j).measurable.comp hXj).mul (hγm i j)))
        (fun r ω => ito_mul (hGb ω) (ito_mul (hb2 i j r ω) (hγb r i j ω))) s s'
    have k3 : ∀ i, IntervalIntegrable
        (fun r => ∑ j, ∫ ω, G ω * (Φ2 i j (fun k => X r k ω) * γ r i j ω) ∂P) volume s s' :=
      fun i => ito_iis fun j => k2 i j
    have e : ∀ r, ∫ ω, G ω * (∑ i, Φ1 i (fun k => X r k ω) * α r i ω +
        (1 / 2) * ∑ i, ∑ j, Φ2 i j (fun k => X r k ω) * γ r i j ω) ∂P =
        ∑ i, (∫ ω, G ω * (Φ1 i (fun k => X r k ω) * α r i ω) ∂P) + (1 / 2) *
          ∑ i, ∑ j, ∫ ω, G ω * (Φ2 i j (fun k => X r k ω) * γ r i j ω) ∂P := fun r => by
      have a1 : ∀ i, Measurable (α r i) := fun i => (hαm i).comp measurable_prodMk_left
      have a2 : ∀ i j, Measurable (γ r i j) := fun i j => (hγm i j).comp measurable_prodMk_left
      exact (ito_split (P := P)
        (fun i => ito_int (hG'.mul ((p1 r i).mul (a1 i)))
          fun ω => ito_mul (hGb ω) (ito_mul (hb1 i r ω) (hαb r i ω)))
        (fun i j => ito_int (hG'.mul ((p2 r i j).mul (a2 i j)))
          fun ω => ito_mul (hGb ω) (ito_mul (hb2 i j r ω) (hγb r i j ω)))).2
    simp only [e]
    rw [intervalIntegral.integral_add (ito_iis fun i => k1 i)
      ((ito_iis fun i => k3 i).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun i _ => k1 i,
      intervalIntegral.integral_finsetSum fun i _ => k3 i]
    simp only [intervalIntegral.integral_finsetSum fun j _ => k2 _ j]
  obtain ⟨j1, eD⟩ := ito_split (P := P) (G := G)
    (f := fun i ω => Φ1 i (fun k => X s k ω) * (X s' i ω - X s i ω))
    (g := fun i j ω => Φ2 i j (fun k => X s k ω) * ((X s' i ω - X s i ω) * (X s' j ω - X s j ω)))
    (fun i => ito_int (hG'.mul ((p1 s i).mul (hDm i)))
      fun ω => ito_mul (hGb ω) (ito_mul (hb1 i s ω) (hDb i ω)))
    (fun i j => ito_int (hG'.mul ((p2 s i j).mul ((hDm i).mul (hDm j))))
      fun ω => ito_mul (hGb ω) (ito_mul (hb2 i j s ω) (ito_mul (hDb i ω) (hDb j ω))))
  have hP : ∀ r, Integrable (fun ω => G ω * Φ (fun i => X r i ω)) P := fun r =>
    ito_int (hG'.mul (hΦ.measurable.comp (hXs' r))) fun ω => ito_mul (hGb ω) (hb0 r ω)
  have hD3 : ∀ i, Integrable (fun ω => |X s' i ω - X s i ω| ^ 3) P := fun i =>
    ito_int (M := (2 * C) ^ 3) ((hDm i).abs.pow_const 3) fun ω => by
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hDb i ω) 3
  have hR : |((∫ ω, G ω * Φ (fun i => X s' i ω) ∂P) - ∫ ω, G ω * Φ (fun i => X s i ω) ∂P) -
      ∫ ω, G ω * (∑ i, Φ1 i (fun k => X s k ω) * (X s' i ω - X s i ω) + (1 / 2) *
        ∑ i, ∑ j, Φ2 i j (fun k => X s k ω) * ((X s' i ω - X s i ω) * (X s' j ω - X s j ω))) ∂P| ≤
      |K| * ∑ i, ∫ ω, |X s' i ω - X s i ω| ^ 3 ∂P := by
    have e0 := integral_sub ((hP s').sub (hP s)) j1
    simp only [Pi.sub_apply] at e0
    rw [← integral_sub (hP s') (hP s), ← e0, ← integral_finsetSum _ fun i _ => hD3 i,
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le (G := ℝ)
      ((integrable_finsetSum _ fun i _ => hD3 i).const_mul _) (ae_of_all _ fun ω => ?_)
    have h := hT (fun k => X s k ω) (fun k => X s' k ω - X s k ω) (fun k => hXb s k ω)
      (fun k => by simpa using hXb s' k ω)
    have e : (fun k => X s k ω) + (fun k => X s' k ω - X s k ω) = fun k => X s' k ω := by
      funext k
      simp
    rw [e] at h
    have h' := h.trans (mul_le_mul_of_nonneg_right (le_abs_self K)
      (Finset.sum_nonneg fun i _ => by positivity))
    have := ito_mul (hGb ω) h'
    rw [one_mul] at this
    refine le_trans (le_of_eq ?_) this
    rw [Real.norm_eq_abs]
    congr 1
    ring
  rw [eD] at hR
  rw [eJ]
  set E := (s' - s) * (M * e + C * ε) with hE
  have s1 : |∑ i, (∫ ω, G ω * (Φ1 i (fun k => X s k ω) * (X s' i ω - X s i ω)) ∂P) -
      ∑ i, ∫ r in s..s', ∫ ω, G ω * (Φ1 i (fun k => X r k ω) * α r i ω) ∂P| ≤ n * E := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => t1 i).trans ?_)
    simp
  have s2 : |∑ i, ∑ j, (∫ ω, G ω * (Φ2 i j (fun k => X s k ω) *
      ((X s' i ω - X s i ω) * (X s' j ω - X s j ω))) ∂P) -
      ∑ i, ∑ j, ∫ r in s..s', ∫ ω, G ω * (Φ2 i j (fun k => X r k ω) * γ r i j ω) ∂P| ≤
      n * (n * E) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => n * E)
      fun i _ => ?_).trans ?_)
    · rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => t2 i j).trans ?_)
      simp
    · simp
  have s3 := (abs_nonneg _).trans s2
  rw [abs_le] at hR s1 s2 ⊢
  constructor <;> linarith [hR.1, hR.2, s1.1, s1.2, s2.1, s2.2]
private theorem ito_core {X : ℝ≥0 → Fin n → Ω → ℝ} {a b : ℝ≥0} (hab : a < b)
    (hXm : ∀ s i, Measurable (X s i)) (hXad : ∀ s i, a ≤ s → s ≤ b → Measurable[F s] (X s i))
    (hXb : ∀ s i ω, |X s i ω| ≤ C) (hXc : ∀ i ω, Continuous (fun s => X s i ω))
    {ρ : ℝ → ℝ} (hρ : Tendsto ρ (𝓝[>] 0) (𝓝 0))
    (h1 : ∀ (s s' : ℝ≥0) (i : Fin n), a ≤ s → s ≤ s' → s' ≤ b → itoH P F s s s'
      (fun ω => X s' i ω - X s i ω) (fun r => α r i) (((s' : ℝ) - s) * ρ ((s' : ℝ) - s)))
    (h2 : ∀ (s s' : ℝ≥0) (i j : Fin n), a ≤ s → s ≤ s' → s' ≤ b → itoH P F s s s'
      (fun ω => (X s' i ω - X s i ω) * (X s' j ω - X s j ω)) (fun r => γ r i j)
      (((s' : ℝ) - s) * ρ ((s' : ℝ) - s))) (hG : Measurable[F a] G) :
    (∫ ω, G ω * Φ (fun i => X b i ω) ∂P) - ∫ ω, G ω * Φ (fun i => X a i ω) ∂P =
      ∫ r in (a : ℝ)..b, ∫ ω, G ω * (∑ i, Φ1 i (fun k => X r.toNNReal k ω) * α r i ω +
        (1 / 2) * ∑ i, ∑ j, Φ2 i j (fun k => X r.toNNReal k ω) * γ r i j ω) ∂P := by
  have hG' : Measurable G := hG.mono (F.le a) le_rfl
  obtain ⟨M, hM, hb0, hb1, hb2⟩ : ∃ M : ℝ, 0 < M ∧ (∀ s ω, |Φ (fun k => X s k ω)| ≤ M) ∧
      (∀ i s ω, |Φ1 i (fun k => X s k ω)| ≤ M) ∧
      ∀ i j s ω, |Φ2 i j (fun k => X s k ω)| ≤ M := by
    have hK : IsCompact (Set.pi univ fun _ : Fin n => Icc (-C) C) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hc : Continuous (fun x => |Φ x| + ∑ i, |Φ1 i x| + ∑ i, ∑ j, |Φ2 i j x|) :=
      (hΦ.abs.add (continuous_finsetSum _ fun i _ => (hΦ1 i).abs)).add
        (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hΦ2 i j).abs)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    have hle : ∀ s ω, |Φ (fun k => X s k ω)| + ∑ i, |Φ1 i (fun k => X s k ω)| +
        ∑ i, ∑ j, |Φ2 i j (fun k => X s k ω)| ≤ |M| + 1 := fun s ω => by
      have := hM (fun k => X s k ω) (fun k _ => abs_le.1 (hXb s k ω))
      have := (le_abs_self _).trans this
      linarith [le_abs_self M]
    have q1 : ∀ s ω, 0 ≤ ∑ i, |Φ1 i (fun k => X s k ω)| := fun s ω =>
      Finset.sum_nonneg fun i _ => abs_nonneg _
    have q2 : ∀ s ω i, 0 ≤ ∑ j, |Φ2 i j (fun k => X s k ω)| := fun s ω i =>
      Finset.sum_nonneg fun j _ => abs_nonneg _
    have q3 : ∀ s ω, 0 ≤ ∑ i, ∑ j, |Φ2 i j (fun k => X s k ω)| := fun s ω =>
      Finset.sum_nonneg fun i _ => q2 s ω i
    refine ⟨|M| + 1, by positivity, fun s ω => ?_, fun i s ω => ?_, fun i j s ω => ?_⟩
    · linarith [hle s ω, q1 s ω, q3 s ω]
    · have := Finset.single_le_sum (f := fun i => |Φ1 i (fun k => X s k ω)|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i)
      linarith [hle s ω, q3 s ω, abs_nonneg (Φ (fun k => X s k ω))]
    · have h3 := Finset.single_le_sum (f := fun j => |Φ2 i j (fun k => X s k ω)|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ j)
      have h4 := Finset.single_le_sum (f := fun i => ∑ j, |Φ2 i j (fun k => X s k ω)|)
        (fun i _ => q2 s ω i) (Finset.mem_univ i)
      linarith [hle s ω, q1 s ω, abs_nonneg (Φ (fun k => X s k ω))]
  have hXv : ∀ s, Measurable (fun ω => fun k => X s k ω) := fun s =>
    Measurable.of_eval fun k => hXm s k
  have hXvc : ∀ ω, Continuous (fun s => fun k => X s k ω) := fun ω =>
    continuous_pi fun k => hXc k ω
  have hXj : ∀ i, Measurable (fun p : ℝ × Ω => X p.1.toNNReal i p.2) := fun i =>
    measurable_uncurry_of_continuous_of_measurable (u := fun (r : ℝ) ω => X r.toNNReal i ω)
      (fun ω => (hXc i ω).comp continuous_real_toNNReal) (fun r => hXm _ i)
  have hXjv : Measurable (fun p : ℝ × Ω => fun k => X p.1.toNNReal k p.2) :=
    Measurable.of_eval fun k => hXj k
  set ψ : ℝ → Ω → ℝ := fun r ω => G ω * (∑ i, Φ1 i (fun k => X r.toNNReal k ω) * α r i ω +
        (1 / 2) * ∑ i, ∑ j, Φ2 i j (fun k => X r.toNNReal k ω) * γ r i j ω) with hψ
  have hψm : Measurable (fun p : ℝ × Ω => ψ p.1 p.2) := by
    refine (hG'.comp measurable_snd).mul (Measurable.add ?_ (Measurable.const_mul ?_ _))
    · exact Finset.measurable_fun_sum Finset.univ fun i _ =>
        ((hΦ1 i).measurable.comp hXjv).mul (hαm i)
    · exact Finset.measurable_fun_sum Finset.univ fun i _ =>
        Finset.measurable_fun_sum Finset.univ fun j _ =>
          ((hΦ2 i j).measurable.comp hXjv).mul (hγm i j)
  have hψb : ∀ r ω, |ψ r ω| ≤ 1 * (n * (M * C) + (1 / 2) * (n * (n * (M * C)))) := fun r ω => by
    refine ito_mul (hGb ω) ((abs_add_le _ _).trans (add_le_add ?_ ?_))
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
        ito_mul (hb1 i _ ω) (hαb r i ω)).trans ?_)
      simp
    · refine ito_mul (by norm_num) ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
        (g := fun _ => n * (M * C)) fun i _ => ?_).trans ?_)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ =>
          ito_mul (hb2 i j _ ω) (hγb r i j ω)).trans ?_)
        simp
      · simp
  have hT0 : (0 : ℝ) < (b : ℝ) - a := sub_pos.2 (by exact_mod_cast hab)
  have hcube : ∀ i, Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      ∫ ω, |X (itoP a b N (k + 1)) i ω - X (itoP a b N k) i ω| ^ 3 ∂P) atTop (𝓝 0) := fun i =>
    ito_cube (F := F) (x := fun s => X s i) hab hC (fun s => hXm s i) (hXc i) (fun s => hXad s i)
      (fun s => hXb s i) (A := C + 4 * C * C) (by positivity)
      fun s s' hs hss hs' G hG hG0 M hM => ito_sq (F := F) (x := fun s => X s i) hC
        (fun s => hXm s i) (fun s => hXad s i) (fun s => hXb s i) (fun r => hαb r i)
        (fun r => hγb r i i) hρ (fun s s' => h1 s s' i) (fun s s' => h2 s s' i i) hs hss hs'
        hG hG0 hM
  set L := (∫ ω, G ω * Φ (fun i => X b i ω) ∂P) - ∫ ω, G ω * Φ (fun i => X a i ω) ∂P with hL
  have main : ∀ ε : ℝ, 0 < ε → |L - ∫ r in (a : ℝ)..b, ∫ ω, ψ r ω ∂P| ≤
      (n + n * n) * (((b : ℝ) - a) * (C * ε)) := by
    intro ε hε
    have u1 : ∀ᶠ N : ℕ in atTop, ∀ i, ∀ k < N,
        ∀ r ∈ Icc (itoP a b N k : ℝ) (itoP a b N (k + 1)),
        ∫ ω, |Φ1 i (fun l => X (itoP a b N k : ℝ).toNNReal l ω) -
          Φ1 i (fun l => X r.toNNReal l ω)| ∂P ≤ ε :=
      eventually_all.2 fun i => ito_uc' (P := P) (φ := fun r ω => Φ1 i (fun l => X r.toNNReal l ω))
        (fun r => (hΦ1 i).measurable.comp (hXv _)) (fun r ω => hb1 i _ ω)
        (fun ω => (hΦ1 i).comp ((hXvc ω).comp continuous_real_toNNReal)) hab.le hε
    have u2 : ∀ᶠ N : ℕ in atTop, ∀ i j, ∀ k < N,
        ∀ r ∈ Icc (itoP a b N k : ℝ) (itoP a b N (k + 1)),
        ∫ ω, |Φ2 i j (fun l => X (itoP a b N k : ℝ).toNNReal l ω) -
          Φ2 i j (fun l => X r.toNNReal l ω)| ∂P ≤ ε :=
      eventually_all.2 fun i => eventually_all.2 fun j =>
        ito_uc' (P := P) (φ := fun r ω => Φ2 i j (fun l => X r.toNNReal l ω))
        (fun r => (hΦ2 i j).measurable.comp (hXv _)) (fun r ω => hb2 i j _ ω)
        (fun ω => (hΦ2 i j).comp ((hXvc ω).comp continuous_real_toNNReal)) hab.le hε
    have lim : Tendsto (fun N : ℕ => |K| * ∑ i, ∑ k ∈ Finset.range N,
        ∫ ω, |X (itoP a b N (k + 1)) i ω - X (itoP a b N k) i ω| ^ 3 ∂P +
        (n + n * n) * (((b : ℝ) - a) * (M * ρ (((b : ℝ) - a) / N) + C * ε))) atTop
        (𝓝 (|K| * ∑ _i : Fin n, (0 : ℝ) +
          (n + n * n) * (((b : ℝ) - a) * (M * 0 + C * ε)))) :=
      ((tendsto_finsetSum _ fun i _ => hcube i).const_mul _).add
        (((((ito_rho hT0 hρ).const_mul M).add_const _).const_mul _).const_mul _)
    simp only [Finset.sum_const_zero, mul_zero, zero_add] at lim
    refine ge_of_tendsto lim ?_
    filter_upwards [u1, u2, eventually_gt_atTop 0] with N v1 v2 hN
    have hNh : (N : ℝ) * (((b : ℝ) - a) / N) = (b : ℝ) - a := by
      have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      field_simp
    have st : ∀ k ∈ Finset.range N,
        |((∫ ω, G ω * Φ (fun i => X (itoP a b N (k + 1)) i ω) ∂P) -
          ∫ ω, G ω * Φ (fun i => X (itoP a b N k) i ω) ∂P) -
          ∫ r in (itoP a b N k : ℝ)..itoP a b N (k + 1), ∫ ω, ψ r ω ∂P| ≤
        |K| * ∑ i, ∫ ω, |X (itoP a b N (k + 1)) i ω - X (itoP a b N k) i ω| ^ 3 ∂P +
          (n + n * n) * ((((b : ℝ) - a) / N) * (M * ρ (((b : ℝ) - a) / N) + C * ε)) := by
      intro k hk
      have hk := Finset.mem_range.1 hk
      have g1 := itoP_ge a b N k
      have g2 := itoP_mono a b N (Nat.le_succ k)
      have g3 := itoP_le hab.le hN hk
      have := ito_step (P := P) (F := F) hC hαm hγm hαb hγb hΦ hΦ1 hΦ2 hT hGb
        (t := itoP a b N k) (X := fun r i ω => X r.toNNReal i ω) (s := itoP a b N k)
        (s' := itoP a b N (k + 1)) (e := ρ (((b : ℝ) - a) / N)) (by exact_mod_cast g2) hM hXj
        (fun i => by simpa using hXad _ i g1 (g2.trans g3)) (fun r => hXb _)
        (fun i G hG hGb => by
          have := h1 _ _ i g1 g2 g3 G hG hGb
          rw [itoP_sub hab.le] at this
          simpa only [Real.toNNReal_coe, itoP_sub hab.le] using this)
        (fun i j G hG hGb => by
          have := h2 _ _ i j g1 g2 g3 G hG hGb
          rw [itoP_sub hab.le] at this
          simpa only [Real.toNNReal_coe, itoP_sub hab.le] using this)
        (fun r => hb0 _) (fun i r => hb1 i _) (fun i j r => hb2 i j _)
        (fun i => v1 i k hk) (fun i j => v2 i j k hk) (hG.mono (F.mono g1) le_rfl)
      simpa only [Real.toNNReal_coe, itoP_sub hab.le] using this
    have tel : L - ∫ r in (a : ℝ)..b, ∫ ω, ψ r ω ∂P = ∑ k ∈ Finset.range N,
        (((∫ ω, G ω * Φ (fun i => X (itoP a b N (k + 1)) i ω) ∂P) -
          ∫ ω, G ω * Φ (fun i => X (itoP a b N k) i ω) ∂P) -
          ∫ r in (itoP a b N k : ℝ)..itoP a b N (k + 1), ∫ ω, ψ r ω ∂P) := by
      rw [Finset.sum_sub_distrib,
        Finset.sum_range_sub (fun k => ∫ ω, G ω * Φ (fun i => X (itoP a b N k) i ω) ∂P),
        intervalIntegral.sum_integral_adjacent_intervals (a := fun k => (itoP a b N k : ℝ))
          fun k _ => ito_ii hψm hψb _ _]
      simp only [itoP_last hab.le hN, itoP_zero, hL]
    rw [tel]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum st).trans (le_of_eq ?_))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    linear_combination ((n + n * n : ℝ) * (M * ρ (((b : ℝ) - a) / N) + C * ε)) * hNh
  have : |L - ∫ r in (a : ℝ)..b, ∫ ω, ψ r ω ∂P| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set c := (n + n * n : ℝ) * (((b : ℝ) - a) * C) with hc
    have hc0 : 0 ≤ c := by positivity
    refine (main (ε / (c + 1)) (by positivity)).trans ?_
    have : (n + n * n : ℝ) * (((b : ℝ) - a) * (C * (ε / (c + 1)))) = c / (c + 1) * ε := by
      rw [hc]
      ring
    rw [this, zero_add]
    exact mul_le_of_le_one_left hε.le ((div_le_one (by positivity)).2 (by linarith))
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
end
end
private theorem ito {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {n : ℕ} (X : ℝ≥0 → Fin n → Ω → ℝ) (a b : ℝ≥0) (hab : a ≤ b) (C : ℝ)
    (hXad : ∀ s i, a ≤ s → s ≤ b → Measurable[F s] (X s i))
    (hXb : ∀ s i ω, a ≤ s → s ≤ b → |X s i ω| ≤ C)
    (hXc : ∀ i ω, ContinuousOn (fun s => X s i ω) (Icc a b))
    (α : ℝ → Fin n → Ω → ℝ) (γ : ℝ → Fin n → Fin n → Ω → ℝ)
    (hαm : ∀ i, Measurable (fun p : ℝ × Ω => α p.1 i p.2))
    (hγm : ∀ i j, Measurable (fun p : ℝ × Ω => γ p.1 i j p.2))
    (hαb : ∀ r i ω, (a : ℝ) ≤ r → r ≤ b → |α r i ω| ≤ C)
    (hγb : ∀ r i j ω, (a : ℝ) ≤ r → r ≤ b → |γ r i j ω| ≤ C)
    (ρ : ℝ → ℝ) (hρ : Tendsto ρ (𝓝[>] 0) (𝓝 0))
    (h1 : ∀ (s s' : ℝ≥0) (i : Fin n), a ≤ s → s ≤ s' → s' ≤ b → ∀ G : Ω → ℝ, Measurable[F s] G →
      (∀ ω, |G ω| ≤ 1) →
      |(∫ ω, G ω * (X s' i ω - X s i ω) ∂P) - ∫ r in (s : ℝ)..s', ∫ ω, G ω * α r i ω ∂P| ≤
        ((s' : ℝ) - s) * ρ ((s' : ℝ) - s))
    (h2 : ∀ (s s' : ℝ≥0) (i j : Fin n), a ≤ s → s ≤ s' → s' ≤ b → ∀ G : Ω → ℝ, Measurable[F s] G →
      (∀ ω, |G ω| ≤ 1) →
      |(∫ ω, G ω * ((X s' i ω - X s i ω) * (X s' j ω - X s j ω)) ∂P) -
          ∫ r in (s : ℝ)..s', ∫ ω, G ω * γ r i j ω ∂P| ≤ ((s' : ℝ) - s) * ρ ((s' : ℝ) - s))
    (Φ : (Fin n → ℝ) → ℝ) (Φ1 : Fin n → (Fin n → ℝ) → ℝ) (Φ2 : Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (hΦ : Continuous Φ) (hΦ1 : ∀ i, Continuous (Φ1 i)) (hΦ2 : ∀ i j, Continuous (Φ2 i j)) (K : ℝ)
    (hT : ∀ x h : Fin n → ℝ, (∀ i, |x i| ≤ C) → (∀ i, |x i + h i| ≤ C) →
      |Φ (x + h) - Φ x - ∑ i, Φ1 i x * h i - (1 / 2) * ∑ i, ∑ j, Φ2 i j x * (h i * h j)| ≤
        K * ∑ i, |h i| ^ 3)
    (G : Ω → ℝ) (hG : Measurable[F a] G) (hGb : ∀ ω, |G ω| ≤ 1) :
    (∫ ω, G ω * Φ (fun i => X b i ω) ∂P) - ∫ ω, G ω * Φ (fun i => X a i ω) ∂P =
      ∫ r in (a : ℝ)..b, ∫ ω, G ω * (∑ i, Φ1 i (fun k => X r.toNNReal k ω) * α r i ω +
        (1 / 2) * ∑ i, ∑ j, Φ2 i j (fun k => X r.toNNReal k ω) * γ r i j ω) ∂P := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i0⟩⟩
  · have e : ∀ s ω, (fun i => X s i ω) = fun i => X a i ω := fun s ω => Subsingleton.elim _ _
    simp [e b]
  have hC : 0 ≤ C := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    exact (abs_nonneg _).trans (hXb a i0 ω le_rfl hab)
  set pr : ℝ≥0 → ℝ≥0 := fun s => max a (min s b) with hpr
  have p1 : ∀ s, a ≤ pr s := fun s => le_max_left _ _
  have p2 : ∀ s, pr s ≤ b := fun s => max_le hab (min_le_right _ _)
  have p3 : ∀ s, a ≤ s → s ≤ b → pr s = s := fun s h h' => by
    simp only [hpr, min_eq_left h', max_eq_right h]
  have p4 : Continuous pr := continuous_const.max (continuous_id.min continuous_const)
  have mI : MeasurableSet {p : ℝ × Ω | p.1 ∈ Icc (a : ℝ) b} := measurable_fst measurableSet_Icc
  have hin : ∀ s s' : ℝ≥0, a ≤ s → s ≤ s' → s' ≤ b → ∀ r ∈ uIcc (s : ℝ) s',
      r ∈ Icc (a : ℝ) b := fun s s' h h' h'' r hr => by
    rw [uIcc_of_le (by exact_mod_cast h')] at hr
    exact ⟨le_trans (by exact_mod_cast h) hr.1, hr.2.trans (by exact_mod_cast h'')⟩
  have h := ito_core (P := P) (F := F) (X := fun s i => X (pr s) i) hC
    (α := fun r i ω => if r ∈ Icc (a : ℝ) b then α r i ω else 0)
    (γ := fun r i j ω => if r ∈ Icc (a : ℝ) b then γ r i j ω else 0)
    (fun i => Measurable.ite mI (hαm i) measurable_const)
    (fun i j => Measurable.ite mI (hγm i j) measurable_const)
    (fun r i ω => by
      split_ifs with hr
      · exact hαb r i ω hr.1 hr.2
      · simpa using hC)
    (fun r i j ω => by
      split_ifs with hr
      · exact hγb r i j ω hr.1 hr.2
      · simpa using hC) hΦ hΦ1 hΦ2 hT hGb hlt
    (fun s i => (hXad _ i (p1 s) (p2 s)).mono (F.le _) le_rfl)
    (fun s i h h' => by
      rw [p3 s h h']
      exact hXad s i h h')
    (fun s i ω => hXb _ i ω (p1 s) (p2 s))
    (fun i ω => (hXc i ω).comp_continuous p4 fun s => ⟨p1 s, p2 s⟩) hρ
    (fun s s' i hs hss hs' G hG hGb => by
      have := h1 s s' i hs hss hs' G hG hGb
      rw [p3 s hs (hss.trans hs'), p3 s' (hs.trans hss) hs']
      refine le_trans (le_of_eq ?_) this
      congr 2
      refine intervalIntegral.integral_congr fun r hr => ?_
      simp only [ite_eq_left (hin s s' hs hss hs' r hr)])
    (fun s s' i j hs hss hs' G hG hGb => by
      have := h2 s s' i j hs hss hs' G hG hGb
      rw [p3 s hs (hss.trans hs'), p3 s' (hs.trans hss) hs']
      refine le_trans (le_of_eq ?_) this
      congr 2
      refine intervalIntegral.integral_congr fun r hr => ?_
      simp only [ite_eq_left (hin s s' hs hss hs' r hr)]) hG
  simp only [p3 a le_rfl hab, p3 b hab le_rfl] at h
  rw [h]
  refine intervalIntegral.integral_congr fun r hr => ?_
  have hr' := hin a b le_rfl hab le_rfl r hr
  have e : pr r.toNNReal = r.toNNReal := p3 _ (NNReal.le_toNNReal_of_coe_le hr'.1)
    (Real.toNNReal_le_iff_le_coe.2 hr'.2)
  simp only [ite_eq_left hr', e]

/-! ### The moment hierarchy -/

private noncomputable def hieX {Ω : Type*} (u : ℝ≥0 → ℝ → Ω → ℝ) (τ : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (s : ℝ≥0) (i : Fin n) (ω : Ω) : ℝ := ha (τ - s) (fun y => u s y ω) (x i)
private noncomputable def hieA {Ω : Type*} (B : ℝ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) (τ : ℝ) {n : ℕ}
    (x : Fin n → ℝ) (r : ℝ) (i : Fin n) (ω : Ω) : ℝ :=
  ∫ y, heatKernel (τ - r) (x i - y) * B (u r.toNNReal y ω)
private noncomputable def hieC {Ω : Type*} (u : ℝ≥0 → ℝ → Ω → ℝ) (τ : ℝ) {n : ℕ}
    (x : Fin n → ℝ) (r : ℝ) (i j : Fin n) (ω : Ω) : ℝ :=
  ∫ y, heatKernel (τ - r) (x i - y) * heatKernel (τ - r) (x j - y) *
    (u r.toNNReal y ω * (1 - u r.toNNReal y ω))
private def hieP1 {n : ℕ} (i : Fin n) (v : Fin n → ℝ) : ℝ := ∏ l, if l = i then 1 else v l
private def hieP2 {n : ℕ} (i j : Fin n) (v : Fin n → ℝ) : ℝ :=
  if i = j then 0 else ∏ l, if l = i ∨ l = j then 1 else v l
/-- generator applied to the product along the averaged field -/
private noncomputable def hieI {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (G : Ω → ℝ)
    (B : ℝ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) (τ : ℝ) {n : ℕ} (x : Fin n → ℝ) (r : ℝ) : ℝ :=
  ∫ ω, G ω * (∑ i, hieP1 i (fun k => hieX u τ x r.toNNReal k ω) * hieA B u τ x r i ω +
    (1 / 2) * ∑ i, ∑ j, hieP2 i j (fun k => hieX u τ x r.toNNReal k ω) * hieC u τ x r i j ω) ∂P

/-! Taylor expansion of the product -/
private lemma hie_abc {a b c S : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : a ^ 3 ≤ S)
    (h2 : b ^ 3 ≤ S) (h3 : c ^ 3 ≤ S) : a * (b * c) ≤ S := by
  obtain ⟨m, hm, h4, h5, h6⟩ : ∃ m, m ^ 3 ≤ S ∧ a ≤ m ∧ b ≤ m ∧ c ≤ m := by
    rcases le_total a b with h | h <;> rcases le_total b c with h' | h' <;>
      rcases le_total a c with h'' | h''
    all_goals first
      | exact ⟨a, h1, by linarith, by linarith, by linarith⟩
      | exact ⟨b, h2, by linarith, by linarith, by linarith⟩
      | exact ⟨c, h3, by linarith, by linarith, by linarith⟩
  have hm0 : 0 ≤ m := ha.trans h4
  calc a * (b * c) ≤ m * (m * m) := by gcongr
    _ = m ^ 3 := by ring
    _ ≤ S := hm
private lemma hie_P1_abs {n : ℕ} {C : ℝ} (hC : 1 ≤ C) (i : Fin n) (v : Fin n → ℝ)
    (hv : ∀ i, |v i| ≤ C) : |hieP1 i v| ≤ C ^ n := by
  unfold hieP1
  rw [Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (g := fun _ => C) (fun _ _ => abs_nonneg _) fun l _ => ?_).trans
    (by simp)
  split_ifs
  · simpa using hC
  · exact hv l
private lemma hie_p2 {n : ℕ} {i j : Fin n} (hij : i ≠ j) (v : Fin n → ℝ) :
    hieP2 i j v = hieP1 i (fun l => if l = j then 1 else v l) := by
  simp [hieP1, hieP2, hij, ite_or]
private lemma hie_P2_abs {n : ℕ} {C : ℝ} (hC : 1 ≤ C) (i j : Fin n) (v : Fin n → ℝ)
    (hv : ∀ i, |v i| ≤ C) : |hieP2 i j v| ≤ C ^ n := by
  by_cases h : i = j
  · simp only [hieP2, h, ite_true, abs_zero]; positivity
  · rw [hie_p2 h]
    exact hie_P1_abs hC i _ fun l => by split_ifs; exacts [by simpa using hC, hv l]
private lemma hie_e1 {n : ℕ} (x h : Fin (n + 1) → ℝ) :
    ∑ i, hieP1 i x * h i = (∏ i : Fin n, x i.succ) * h 0 +
      x 0 * ∑ i : Fin n, hieP1 i (fun i => x i.succ) * h i.succ := by
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp [hieP1, Fin.prod_univ_succ, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, mul_assoc]
private lemma hie_e2 {n : ℕ} (x h : Fin (n + 1) → ℝ) :
    ∑ i, ∑ j, hieP2 i j x * (h i * h j) =
      2 * h 0 * (∑ i : Fin n, hieP1 i (fun i => x i.succ) * h i.succ) +
      x 0 * ∑ i : Fin n, ∑ j : Fin n, hieP2 i j (fun i => x i.succ) * (h i.succ * h j.succ) := by
  have q1 : ∀ j : Fin n, hieP2 0 j.succ x = hieP1 j (fun i => x i.succ) := fun j => by
    simp [hieP1, hieP2, Fin.prod_univ_succ, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  have q2 : ∀ j : Fin n, hieP2 j.succ 0 x = hieP1 j (fun i => x i.succ) := fun j => by
    simp [hieP1, hieP2, Fin.prod_univ_succ, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  have q3 : ∀ i j : Fin n, hieP2 i.succ j.succ x = x 0 * hieP2 i j (fun i => x i.succ) :=
    fun i j => by
    by_cases hij : i = j <;>
    simp [hieP2, hij, Fin.prod_univ_succ, (Fin.succ_ne_zero _).symm]
  have q4 : hieP2 0 0 x = 0 := by simp [hieP2]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ (n := n), q1, q2, q3, q4]
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have r1 : ∀ i : Fin n, hieP1 i (fun i => x i.succ) * (h i.succ * h 0) =
    h 0 * (hieP1 i (fun i => x i.succ) * h i.succ) := fun i => by ring
  have r2 : ∀ i : Fin n, hieP1 i (fun i => x i.succ) * (h 0 * h i.succ) =
    h 0 * (hieP1 i (fun i => x i.succ) * h i.succ) := fun i => by ring
  have r3 : ∀ i : Fin n, 2 * h 0 * (hieP1 i (fun i => x i.succ) * h i.succ) =
    2 * (h 0 * (hieP1 i (fun i => x i.succ) * h i.succ)) := fun i => by ring
  simp_rw [r1, r2, r3, Finset.mul_sum, mul_assoc, ← Finset.mul_sum]
  ring
private lemma hie_fin {x₀ h₀ R p E1 E2 S S' C K D : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (h : |R - p - E1 - 1 / 2 * E2| ≤ K * S') (h1 : |x₀ + h₀| ≤ C) (hE2 : |h₀ * E2| ≤ D * S)
    (hS : S' ≤ S) : |(x₀ + h₀) * R - x₀ * p - (p * h₀ + x₀ * E1) -
      1 / 2 * (2 * h₀ * E1 + x₀ * E2)| ≤ (C * K + D) * S := by
  have : (x₀ + h₀) * R - x₀ * p - (p * h₀ + x₀ * E1) - 1 / 2 * (2 * h₀ * E1 + x₀ * E2) =
    (x₀ + h₀) * (R - p - E1 - 1 / 2 * E2) + 1 / 2 * (h₀ * E2) := by ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul (1 / 2)]
  have a1 : |x₀ + h₀| * |R - p - E1 - 1 / 2 * E2| ≤ C * (K * S) :=
    mul_le_mul h1 (h.trans (mul_le_mul_of_nonneg_left hS hK)) (abs_nonneg _) hC
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  nlinarith [abs_nonneg (h₀ * E2)]
private lemma hie_taylor (C : ℝ) (hC : 1 ≤ C) (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x h : Fin n → ℝ,
    (∀ i, |x i| ≤ C) → (∀ i, |x i + h i| ≤ C) →
    |∏ i, (x i + h i) - ∏ i, x i - ∑ i, hieP1 i x * h i -
      (1 / 2) * ∑ i, ∑ j, hieP2 i j x * (h i * h j)| ≤ K * ∑ i, |h i| ^ 3 := by
  induction n with
  | zero => exact ⟨0, le_rfl, by intro x h _ _; simp⟩
  | succ n IH =>
    obtain ⟨K, hK, ih⟩ := IH
    refine ⟨C * K + n ^ 2 * C ^ n, by positivity, fun x h hx hxh => ?_⟩
    have h0 := ih (fun i => x i.succ) (fun i => h i.succ) (fun i => hx _) (fun i => hxh _)
    have hS : ∑ i, |h i| ^ 3 = |h 0| ^ 3 + ∑ i : Fin n, |h i.succ| ^ 3 := Fin.sum_univ_succ _
    have hSi : ∀ i, |h i| ^ 3 ≤ ∑ i, |h i| ^ 3 := fun i =>
      Finset.single_le_sum (f := fun i => |h i| ^ 3) (fun _ _ => by positivity) (Finset.mem_univ i)
    have e1 := hie_e1 x h
    have e2 := hie_e2 x h
    set E1 := ∑ i : Fin n, hieP1 i (fun i => x i.succ) * h i.succ
    set E2 := ∑ i : Fin n, ∑ j : Fin n, hieP2 i j (fun i => x i.succ) * (h i.succ * h j.succ)
    set S := ∑ i, |h i| ^ 3
    set S' := ∑ i : Fin n, |h i.succ| ^ 3
    have hE2 : |h 0 * E2| ≤ n ^ 2 * C ^ n * S := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ i : Fin n, |h 0 * ∑ j : Fin n, hieP2 i j (fun i => x i.succ) *
          (h i.succ * h j.succ)| ≤ n * (C ^ n * S) := fun i => by
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ (C ^ n * S) fun j _ => ?_).trans (by simp)
        have : h 0 * (hieP2 i j (fun i => x i.succ) * (h i.succ * h j.succ)) =
          hieP2 i j (fun i => x i.succ) * (h 0 * (h i.succ * h j.succ)) := by ring
        rw [this, abs_mul, abs_mul (h 0), abs_mul (h _)]
        exact mul_le_mul (hie_P2_abs hC i j _ fun i => hx _) (hie_abc (abs_nonneg _) (abs_nonneg _)
          (abs_nonneg _) (hSi _) (hSi _) (hSi _)) (by positivity) (by positivity)
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => this i).trans (le_of_eq ?_)
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hSS : S' ≤ S := by rw [hS]; linarith [pow_nonneg (abs_nonneg (h 0)) 3]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, e1, e2]
    exact hie_fin hK (by linarith) h0 (hxh 0) hE2 hSS

/-! Fubini -/
section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
private lemma hie_fub {n : ℕ} {r : ℝ} (x : Fin n → ℝ) (g : Fin n → ℝ → Ω → ℝ)
    (hg : ∀ l, Measurable fun p : ℝ × Ω => g l p.1 p.2) {K : ℝ} (hK : ∀ l y ω, |g l y ω| ≤ K)
    (G : Ω → ℝ) (hG : Measurable G) (hGb : ∀ ω, |G ω| ≤ 1) :
    Integrable (fun ω => G ω * ∏ l, ∫ y, heatKernel r (x l - y) * g l y ω) P ∧
    ∫ ω, G ω * ∏ l, (∫ y, heatKernel r (x l - y) * g l y ω) ∂P =
      PP r (fun w => ∫ ω, G ω * ∏ l, g l (w l) ω ∂P) x ∧
    Integrable (fun w : Fin n → ℝ => (∏ l, heatKernel r (x l - w l)) *
      ∫ ω, G ω * ∏ l, g l (w l) ω ∂P) := by
  have key : ∀ ω, G ω * ∏ l, ∫ y, heatKernel r (x l - y) * g l y ω =
      ∫ w : Fin n → ℝ, (∏ l, heatKernel r (x l - w l)) * (G ω * ∏ l, g l (w l) ω) := fun ω => by
    rw [← integral_fintype_prod_volume_eq_prod (fun l y => heatKernel r (x l - y) * g l y ω),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [Finset.prod_mul_distrib]; ring
  have hm : Measurable fun p : Ω × (Fin n → ℝ) => G p.1 * ∏ l, g l (p.2 l) p.1 :=
    (hG.comp measurable_fst).mul (Finset.measurable_prod _ fun l _ =>
      (hg l).comp (f := fun p : Ω × (Fin n → ℝ) => (p.2 l, p.1))
        (((measurable_pi_apply l).comp measurable_snd).prodMk measurable_fst))
  have hi : Integrable (fun w : Fin n → ℝ => ∏ l, heatKernel r (x l - w l)) :=
    Integrable.fintype_prod (f := fun l y => heatKernel r (x l - y)) fun l => hk_integrable r (x l)
  have hint : Integrable (fun p : Ω × (Fin n → ℝ) => (∏ l, heatKernel r (x l - p.2 l)) *
      (G p.1 * ∏ l, g l (p.2 l) p.1)) (P.prod volume) := by
    refine (hi.comp_snd P).mul_bdd (c := K ^ n) hm.aestronglyMeasurable
      (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    calc |G p.1| * ∏ l, |g l (p.2 l) p.1| ≤ 1 * ∏ l : Fin n, K := by
          refine mul_le_mul (hGb _) (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
            fun l _ => hK _ _ _) (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
      _ = K ^ n := by simp
  simp_rw [key]
  have h3 := hint.integral_prod_right
  simp_rw [integral_const_mul] at h3
  refine ⟨hint.integral_prod_left, ?_, h3⟩
  rw [integral_integral_swap hint]
  unfold PP
  simp_rw [integral_const_mul]
private lemma hie_fub1 {k : ℝ → ℝ} (hk : Integrable k) {g : ℝ → Ω → ℝ}
    (hg : Measurable fun p : ℝ × Ω => g p.1 p.2) {K : ℝ} (hK : ∀ y ω, |g y ω| ≤ K)
    {G : Ω → ℝ} (hG : Measurable G) (hGb : ∀ ω, |G ω| ≤ 1) :
    ∫ ω, G ω * (∫ y, k y * g y ω) ∂P = ∫ y, k y * ∫ ω, G ω * g y ω ∂P := by
  have hm : Measurable fun p : Ω × ℝ => G p.1 * g p.2 p.1 :=
    (hG.comp measurable_fst).mul (hg.comp measurable_swap)
  have hint : Integrable (fun p : Ω × ℝ => k p.2 * (G p.1 * g p.2 p.1)) (P.prod volume) := by
    refine (hk.comp_snd P).mul_bdd (c := K) hm.aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ 1 * K := mul_le_mul (hGb _) (hK _ _) (abs_nonneg _) zero_le_one
      _ = K := one_mul _
  have key : ∀ ω, G ω * (∫ y, k y * g y ω) = ∫ y, k y * (G ω * g y ω) := fun ω => by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    ring
  simp_rw [key, ← integral_const_mul]
  exact integral_integral_swap hint
/-- the cross terms of the quadratic covariation are negligible -/
private lemma hie_cross {A A' D D' G : Ω → ℝ} {C K δ I M : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hAm : Measurable A) (hAm' : Measurable A') (hDm : Measurable D)
    (hDm' : Measurable D') (hG : Measurable G) (hGb : ∀ ω, |G ω| ≤ 1) (hA : ∀ ω, |A ω| ≤ M)
    (hA' : ∀ ω, |A' ω| ≤ M) (hD : ∀ ω, |D ω| ≤ C * δ) (hD' : ∀ ω, |D' ω| ≤ C * δ)
    (hN : ∫ ω, (A ω - D ω) ^ 2 ∂P ≤ K * δ) (hN' : ∫ ω, (A' ω - D' ω) ^ 2 ∂P ≤ K * δ)
    (hI : ∫ ω, G ω * ((A ω - D ω) * (A' ω - D' ω)) ∂P = I) :
    |(∫ ω, G ω * (A ω * A' ω) ∂P) - I| ≤ δ * (C * (K + 1) * √δ + C ^ 2 * δ) := by
  have hb : ∀ {f : Ω → ℝ} {R : ℝ}, Measurable f → (∀ ω, |f ω| ≤ R) → MemLp f ⊤ P :=
    fun hf hR => memLp_top_of_bound hf.aestronglyMeasurable _ (.of_forall hR)
  have mG := hb hG hGb
  have mN := (hb hAm hA).sub (hb hDm hD)
  have mN' := (hb hAm' hA').sub (hb hDm' hD')
  have hCδ : 0 ≤ C * δ := by positivity
  have hq : 0 < √δ := Real.sqrt_pos.2 hδ
  have hq2 : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  have i1 : Integrable (fun ω => G ω * (A ω * A' ω)) P :=
    (mG.fun_mul (r := ⊤) ((hb hAm hA).fun_mul (r := ⊤) (hb hAm' hA'))).integrable le_top
  have i2 : Integrable (fun ω => G ω * ((A ω - D ω) * (A' ω - D' ω))) P :=
    (mG.fun_mul (r := ⊤) (mN.fun_mul (r := ⊤) mN')).integrable le_top
  have i3 : Integrable (fun ω => (A ω - D ω) ^ 2) P := (mN.mono_exponent le_top).integrable_sq
  have i4 : Integrable (fun ω => (A' ω - D' ω) ^ 2) P := (mN'.mono_exponent le_top).integrable_sq
  have amgm : ∀ z : ℝ, |z| ≤ (1 / (2 * √δ)) * z ^ 2 + √δ / 2 := fun z => by
    have : (1 / (2 * √δ)) * z ^ 2 + √δ / 2 - |z| = (|z| - √δ) ^ 2 / (2 * √δ) := by
      rw [← sq_abs z]; field_simp; ring
    have : 0 ≤ (|z| - √δ) ^ 2 / (2 * √δ) := by positivity
    linarith
  rw [← hI, ← integral_sub i1 i2]
  have hpt : ∀ ω, ‖G ω * (A ω * A' ω) - G ω * ((A ω - D ω) * (A' ω - D' ω))‖ ≤
      C * δ * ((1 / (2 * √δ)) * (A ω - D ω) ^ 2 + (1 / (2 * √δ)) * (A' ω - D' ω) ^ 2) +
        (C * δ * √δ + C * δ * (C * δ)) := fun ω => by
    have : G ω * (A ω * A' ω) - G ω * ((A ω - D ω) * (A' ω - D' ω)) =
      G ω * ((A ω - D ω) * D' ω + D ω * (A' ω - D' ω) + D ω * D' ω) := by ring
    rw [this, Real.norm_eq_abs, abs_mul]
    have b1 : |(A ω - D ω) * D' ω + D ω * (A' ω - D' ω) + D ω * D' ω| ≤
        |A ω - D ω| * (C * δ) + (C * δ) * |A' ω - D' ω| + (C * δ) * (C * δ) := by
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      gcongr
      · exact hD' ω
      · exact hD ω
      · exact hD ω
      · exact hD' ω
    have b2 := mul_le_mul_of_nonneg_left (amgm (A ω - D ω)) hCδ
    have b3 := mul_le_mul_of_nonneg_left (amgm (A' ω - D' ω)) hCδ
    have b4 : |G ω| * |(A ω - D ω) * D' ω + D ω * (A' ω - D' ω) + D ω * D' ω| ≤
      1 * |(A ω - D ω) * D' ω + D ω * (A' ω - D' ω) + D ω * D' ω| :=
      mul_le_mul_of_nonneg_right (hGb ω) (abs_nonneg _)
    nlinarith
  have i5 : Integrable (fun ω => (1 / (2 * √δ)) * (A ω - D ω) ^ 2 +
      (1 / (2 * √δ)) * (A' ω - D' ω) ^ 2) P := (i3.const_mul _).add (i4.const_mul _)
  refine (norm_integral_le_of_norm_le ?_ (.of_forall hpt)).trans ?_
  · exact (i5.const_mul _).add (integrable_const _)
  rw [integral_add (i5.const_mul _) (integrable_const _),
    integral_const_mul, integral_add (i3.const_mul _) (i4.const_mul _), integral_const_mul,
    integral_const_mul]
  have c1 : (1 / (2 * √δ)) * (∫ ω, (A ω - D ω) ^ 2 ∂P) ≤ K * √δ / 2 := by
    refine (mul_le_mul_of_nonneg_left hN (by positivity)).trans (le_of_eq ?_)
    nth_rw 2 [← hq2]; field_simp
  have c2 : (1 / (2 * √δ)) * (∫ ω, (A' ω - D' ω) ^ 2 ∂P) ≤ K * √δ / 2 := by
    refine (mul_le_mul_of_nonneg_left hN' (by positivity)).trans (le_of_eq ?_)
    nth_rw 2 [← hq2]; field_simp
  have := mul_le_mul_of_nonneg_left (add_le_add c1 c2) hCδ
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  nlinarith
end

/-! The averaged field -/
section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {B f : ℝ → ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → ℝ → Ω → ℝ}
private lemma hie_um (h : Sol B f P F u) :
    Measurable (fun p : (ℝ≥0 × ℝ) × Ω => u p.1.1 p.1.2 p.2) :=
  field_meas (fun t x => (h.adapted t x).mono (F.le t) le_rfl) h.cont
private lemma hie_umr (h : Sol B f P F u) (r : ℝ≥0) : Measurable fun p : ℝ × Ω => u r p.1 p.2 :=
  (hie_um h).comp (f := fun p : ℝ × Ω => ((r, p.1), p.2))
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
private lemma hie_umt (h : Sol B f P F u) :
    Measurable fun p : (ℝ × Ω) × ℝ => u p.1.1.toNNReal p.2 p.1.2 :=
  (hie_um h).comp (f := fun p : (ℝ × Ω) × ℝ => ((p.1.1.toNNReal, p.2), p.1.2))
    (((measurable_real_toNNReal.comp (measurable_fst.comp measurable_fst)).prodMk
      measurable_snd).prodMk (measurable_snd.comp measurable_fst))
private lemma hie_hkm (τ a : ℝ) :
    Measurable fun p : (ℝ × Ω) × ℝ => heatKernel (τ - p.1.1) (a - p.2) :=
  hk_meas.comp (f := fun p : (ℝ × Ω) × ℝ => (τ - p.1.1, a - p.2))
    ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
      (measurable_const.sub measurable_snd))
private lemma hie_Am (hB : Measurable B) (h : Sol B f P F u) (τ : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (i : Fin n) : Measurable (fun p : ℝ × Ω => hieA B u τ x p.1 i p.2) :=
  ((hie_hkm τ (x i)).mul (hB.comp (hie_umt h))).stronglyMeasurable.integral_prod_right'.measurable
private lemma hie_Cm (h : Sol B f P F u) (τ : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (i j : Fin n) : Measurable (fun p : ℝ × Ω => hieC u τ x p.1 i j p.2) :=
  (((hie_hkm τ (x i)).mul (hie_hkm τ (x j))).mul ((hie_umt h).mul
    (measurable_const.sub (hie_umt h)))).stronglyMeasurable.integral_prod_right'.measurable
omit mΩ in
private lemma hie_had {m : MeasurableSpace Ω} {g : ℝ → Ω → ℝ} (hm : ∀ y, Measurable (g y))
    (hc : ∀ ω, Continuous fun y => g y ω) (r x : ℝ) :
    Measurable (fun ω => ha r (fun y => g y ω) x) := by
  have hj : Measurable (fun p : Ω × ℝ => g p.2 p.1) :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun y ω => g y ω) hc hm).comp
      measurable_swap
  unfold ha
  split_ifs
  · exact hm x
  · exact ((((hk_cont r).measurable.comp (measurable_const.sub measurable_snd)).mul
      hj).stronglyMeasurable.integral_prod_right').measurable
private lemma hie_uc (h : Sol B f P F u) (s : ℝ≥0) (ω : Ω) : Continuous fun y => u s y ω :=
  (h.cont ω).comp (Continuous.prodMk_right s)
private lemma hie_Xad (h : Sol B f P F u) (τ : ℝ) {n : ℕ} (x : Fin n → ℝ) (s : ℝ≥0) (i : Fin n) :
    Measurable[F s] (hieX u τ x s i) :=
  hie_had (m := F s) (h.adapted s) (hie_uc h s) _ _
private lemma hie_Xm (h : Sol B f P F u) (τ : ℝ) {n : ℕ} (x : Fin n → ℝ) (s : ℝ≥0) (i : Fin n) :
    Measurable (hieX u τ x s i) := (hie_Xad h τ x s i).mono (F.le s) le_rfl
private lemma hie_Xmem (h : Sol B f P F u) {τ : ℝ} {n : ℕ} (x : Fin n → ℝ) {s : ℝ≥0}
    (hs : (s : ℝ) ≤ τ) (i : Fin n) (ω : Ω) : hieX u τ x s i ω ∈ Icc (0 : ℝ) 1 :=
  ha_mem (by linarith) (hie_uc h s ω).measurable (fun y => h.mem s y ω) _
private lemma hie_avg {r K : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) {g : ℝ → ℝ} (hg : ∀ y, |g y| ≤ K)
    (x : ℝ) : |∫ y, heatKernel r (x - y) * g y| ≤ K := by
  have h1 : ∫ y, heatKernel r (x - y) ≤ 1 := by
    rcases hr.eq_or_lt with rfl | h0
    · simp [heatKernel]
    · exact (hk_integral h0 x).le
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hk_integrable r x).mul_const K)
    (.of_forall fun y => ?_)).trans ?_
  · rw [norm_mul, Real.norm_of_nonneg (hk_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hg y) (hk_nonneg _ _)
  · rw [integral_mul_const]; exact mul_le_of_le_one_left hK h1
private lemma hie_Ab {C : ℝ} (hBb : ∀ z ∈ Icc (0 : ℝ) 1, |B z| ≤ C) (h : Sol B f P F u) {τ : ℝ}
    {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : r ≤ τ) (i : Fin n) (ω : Ω) :
    |hieA B u τ x r i ω| ≤ C :=
  hie_avg (by linarith) ((abs_nonneg _).trans (hBb 0 (by simp))) (fun y => hBb _ (h.mem _ _ _)) _
private lemma hie_uu {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : |z * (1 - z)| ≤ 1 := by
  obtain ⟨h0, h1⟩ := hz
  rw [abs_of_nonneg (mul_nonneg h0 (by linarith))]; nlinarith
private lemma hie_hks {d r : ℝ} (hd : 0 < d) (hr : d ≤ r) (y : ℝ) :
    |heatKernel r y| ≤ 1 / √d := by
  rw [abs_of_nonneg (hk_nonneg _ _)]
  exact (hk_le_one_div_sqrt (hd.trans_le hr) y).trans
    (one_div_le_one_div_of_le (Real.sqrt_pos.2 hd) (Real.sqrt_le_sqrt hr))
private lemma hie_Cb (h : Sol B f P F u) {τ d : ℝ} (hd : 0 < d)
    {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : d ≤ τ - r) (i j : Fin n) (ω : Ω) :
    |hieC u τ x r i j ω| ≤ 1 / √d := by
  unfold hieC
  simp_rw [mul_assoc]
  refine hie_avg (by linarith) (by positivity) (fun y => ?_) _
  rw [abs_mul]
  exact (mul_le_mul (hie_hks hd hr _) (hie_uu (h.mem _ _ _)) (abs_nonneg _)
    (by positivity)).trans (mul_one _).le
private lemma hie_A1 (hB : Measurable B) {C : ℝ} (hBb : ∀ z ∈ Icc (0 : ℝ) 1, |B z| ≤ C)
    (h : Sol B f P F u) {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (x : Fin n → ℝ) (i : Fin n) {s s' : ℝ≥0}
    (hs : s ≤ s') (hs' : (s' : ℝ) ≤ τ) {G : Ω → ℝ} (hG : Measurable[F s] G)
    (hGb : ∀ ω, |G ω| ≤ 1) : ∫ ω, G ω * (hieX u τ x s' i ω - hieX u τ x s i ω) ∂P =
      ∫ r in (s : ℝ)..s', ∫ ω, G ω * hieA B u τ x r i ω ∂P := by
  have := h.prob
  refine (h.R1 τ (x i) s s' hτ hs hs' G hG hGb).trans ?_
  refine intervalIntegral.integral_congr fun r _ => ?_
  exact (hie_fub1 (hk_integrable _ _) (hB.comp (hie_umr h _)) (fun y ω => hBb _ (h.mem _ _ _))
    (hG.mono (F.le s) le_rfl) hGb).symm
private lemma hie_A2 (h : Sol B f P F u) {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (x : Fin n → ℝ)
    (i j : Fin n) {s s' : ℝ≥0}
    (hs : s ≤ s') (hs' : (s' : ℝ) < τ) {G : Ω → ℝ} (hG : Measurable[F s] G)
    (hGb : ∀ ω, |G ω| ≤ 1) : ∫ ω, G ω * ((hieX u τ x s' i ω - hieX u τ x s i ω -
        ∫ r in (s : ℝ)..s', hieA B u τ x r i ω) * (hieX u τ x s' j ω - hieX u τ x s j ω -
        ∫ r in (s : ℝ)..s', hieA B u τ x r j ω)) ∂P =
      ∫ r in (s : ℝ)..s', ∫ ω, G ω * hieC u τ x r i j ω ∂P := by
  have := h.prob
  refine (h.R2 τ (x i) (x j) s s' hτ hs hs'.le G hG hGb).trans ?_
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le (by exact_mod_cast hs)] at hr
  have hd : 0 < τ - s' := by linarith
  refine (hie_fub1 ((hk_integrable (τ - r) (x i)).mul_bdd (c := 1 / √(τ - s'))
    ((hk_cont _).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (.of_forall fun y => hie_hks hd (by linarith [hr.2]) _))
    ((hie_umr h _).mul (measurable_const.sub (hie_umr h _))) (fun y ω => hie_uu (h.mem _ _ _))
    (hG.mono (F.le s) le_rfl) hGb).symm
/-- Itô's formula before the terminal time -/
private lemma hie_ito (hB : Measurable B) {C : ℝ} (hBb : ∀ z ∈ Icc (0 : ℝ) 1, |B z| ≤ C)
    (h : Sol B f P F u) {τ : ℝ} {n : ℕ} (x : Fin n → ℝ) {a b : ℝ≥0}
    (hab : a ≤ b) (hb : (b : ℝ) < τ) {G : Ω → ℝ} (hG : Measurable[F a] G)
    (hGb : ∀ ω, |G ω| ≤ 1) :
    (∫ ω, G ω * ∏ i, hieX u τ x b i ω ∂P) - ∫ ω, G ω * ∏ i, hieX u τ x a i ω ∂P =
      ∫ r in (a : ℝ)..b, hieI P G B u τ x r := by
  have := h.prob
  have hτ : 0 < τ := b.2.trans_lt hb
  have hd : 0 < τ - b := by linarith
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hBb 0 (by simp))
  obtain ⟨M, hM1, hMC, hMd⟩ : ∃ M : ℝ, 1 ≤ M ∧ C ≤ M ∧ 1 / √(τ - b) ≤ M := by
    have : 0 ≤ 1 / √(τ - b) := by positivity
    exact ⟨1 + C + 1 / √(τ - b), by linarith, by linarith, by linarith⟩
  have hM0 : 0 ≤ M := by linarith
  obtain ⟨K, -, hK⟩ := hie_taylor M hM1 n
  have hXb : ∀ (s : ℝ≥0) i ω, s ≤ b → |hieX u τ x s i ω| ≤ 1 := fun s i ω hs => by
    have := hie_Xmem h x (s := s) (τ := τ) ((NNReal.coe_le_coe.2 hs).trans hb.le) i ω
    rw [abs_of_nonneg this.1]; exact this.2
  have hAM : ∀ r i ω, (a : ℝ) ≤ r → r ≤ b → |hieA B u τ x r i ω| ≤ M := fun r i ω _ hr =>
    (hie_Ab hBb h x (hr.trans hb.le) i ω).trans hMC
  have hCM : ∀ r i j ω, (a : ℝ) ≤ r → r ≤ b → |hieC u τ x r i j ω| ≤ M := fun r i j ω _ hr =>
    (hie_Cb h hd x (by linarith) i j ω).trans hMd
  refine ito (F := F) (hieX u τ x) a b hab M (fun s i _ _ => hie_Xad h τ x s i)
    (fun s i ω _ hs => (hXb s i ω hs).trans hM1) (fun i ω => ?_) (hieA B u τ x) (hieC u τ x)
    (hie_Am hB h τ x) (hie_Cm h τ x) hAM hCM
    (fun δ => M * (M + 1) * √δ + M ^ 2 * δ) ?_ ?_ ?_ (fun v => ∏ i, v i) hieP1 hieP2
    (continuous_finsetProd _ fun l _ => continuous_apply l) ?_ ?_ K hK G hG hGb
  · exact (ha_field_cont (g := fun s y => u s y ω) (h.cont ω) (fun s y => h.mem s y ω) τ
      (x i)).mono fun s hs => (NNReal.coe_le_coe.2 hs.2).trans hb.le
  · refine (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  · intro s s' i _ hs hs' G hG hGb
    rw [hie_A1 hB hBb h hτ x i hs ((NNReal.coe_le_coe.2 hs').trans hb.le) hG hGb, sub_self,
      abs_zero]
    have : (0 : ℝ) ≤ (s' : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hs)
    positivity
  · intro s s' i j has hs hs' G hG hGb
    rcases hs.eq_or_lt with rfl | hlt
    · simp
    have hδ : (0 : ℝ) < (s' : ℝ) - s := sub_pos.2 (NNReal.coe_lt_coe.2 hlt)
    have hs'τ : (s' : ℝ) < τ := (NNReal.coe_le_coe.2 hs').trans_lt hb
    have hDm : ∀ i, Measurable fun ω => ∫ r in (s : ℝ)..s', hieA B u τ x r i ω := fun i => by
      simp_rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hs)]
      exact ((hie_Am hB h τ x i).comp measurable_swap).stronglyMeasurable.integral_prod_right'
        |>.measurable
    have hDb : ∀ i ω, |∫ r in (s : ℝ)..s', hieA B u τ x r i ω| ≤ M * ((s' : ℝ) - s) :=
      fun i ω => by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun r hr => ?_).trans
        (by rw [abs_of_pos hδ])
      rw [uIoc_of_le (NNReal.coe_le_coe.2 hs)] at hr
      exact hAM r i ω ((NNReal.coe_le_coe.2 has).trans hr.1.le)
        (hr.2.trans (NNReal.coe_le_coe.2 hs'))
    have hN : ∀ i, ∫ ω, (hieX u τ x s' i ω - hieX u τ x s i ω -
        ∫ r in (s : ℝ)..s', hieA B u τ x r i ω) ^ 2 ∂P ≤ M * ((s' : ℝ) - s) := fun i => by
      have e := hie_A2 h hτ x i i hs hs'τ (G := fun _ => 1) measurable_const (by simp)
      simp only [one_mul, ← pow_two] at e
      rw [e]
      refine (Real.le_norm_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const
        (C := M) fun r hr => ?_).trans (by rw [abs_of_pos hδ]))
      rw [uIoc_of_le (NNReal.coe_le_coe.2 hs)] at hr
      refine (norm_integral_le_of_norm_le_const (C := M) (.of_forall fun ω =>
        hCM r i i ω ((NNReal.coe_le_coe.2 has).trans hr.1.le)
          (hr.2.trans (NNReal.coe_le_coe.2 hs')))).trans (by simp)
    exact hie_cross hδ hM0 (((hie_Xm h τ x s' i).sub (hie_Xm h τ x s i)))
      (((hie_Xm h τ x s' j).sub (hie_Xm h τ x s j))) (hDm i) (hDm j) (hG.mono (F.le s) le_rfl) hGb
      (M := 1 + 1) (fun ω => (abs_sub _ _).trans (add_le_add (hXb _ _ _ hs') (hXb _ _ _
        (hs.trans hs')))) (fun ω => (abs_sub _ _).trans (add_le_add (hXb _ _ _ hs') (hXb _ _ _
        (hs.trans hs')))) (hDb i) (hDb j) (hN i) (hN j) (hie_A2 h hτ x i j hs hs'τ hG hGb)
  · intro i
    unfold hieP1
    refine continuous_finsetProd _ fun l _ => ?_
    split_ifs <;> fun_prop
  · intro i j
    unfold hieP2
    split_ifs with hij
    · exact continuous_const
    refine continuous_finsetProd _ fun l _ => ?_
    split_ifs <;> fun_prop
end

/-! Conversion into heat averages of moments -/
private lemma hie_cf {n : ℕ} (w : Fin n → ℝ) (g : ℝ → ℝ) : ((cf w).map g).prod = ∏ i, g (w i) := by
  unfold cf; rw [Multiset.map_map]; rfl
private lemma hie_ce {n : ℕ} (w : Fin n → ℝ) (i : Fin n) (g : ℝ → ℝ) :
    ((ce w i).map g).prod = hieP1 i (fun l => g (w l)) := by
  unfold ce hieP1
  rw [Multiset.map_map, ← Finset.prod_erase Finset.univ (a := i)
    (f := fun l => if l = i then 1 else g (w l)) (by simp)]
  exact Finset.prod_congr rfl fun l hl => by rw [ite_eq_right (Finset.ne_of_mem_erase hl)]; rfl
private lemma hie_p1 {n : ℕ} (i : Fin n) (v : Fin n → ℝ) (a : ℝ) :
    hieP1 i v * a = ∏ l, if l = i then a else v l := by
  unfold hieP1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun l => if l = i then a else v l) (Finset.mem_univ i)]
  simp only [ite_true, one_mul]
  rw [mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun l hl => by
    rw [ite_eq_right (Finset.ne_of_mem_erase hl), ite_eq_right (Finset.ne_of_mem_erase hl)]
private lemma hie_p3 {n : ℕ} {i j : Fin n} (hij : i ≠ j) (v : Fin n → ℝ) :
    hieP1 i (fun l => if l = j then 1 else v l) * v i = hieP1 j v := by
  rw [hie_p1]
  unfold hieP1
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases h : l = i
  · subst h; simp [hij]
  · simp [h]
private lemma hie_P1_mem {n : ℕ} (i : Fin n) {v : Fin n → ℝ} (hv : ∀ l, v l ∈ Icc (0 : ℝ) 1) :
    |hieP1 i v| ≤ 1 :=
  (hie_P1_abs le_rfl i v fun l => by rw [abs_of_nonneg (hv l).1]; exact (hv l).2).trans (by simp)
private lemma hie_sym {n : ℕ} (S : Fin n → Fin n → ℝ) (h0 : ∀ i, S i i = 0)
    (hs : ∀ i j, S i j = S j i) :
    (1 / 2) * ∑ i, ∑ j, S i j = ∑ i, ∑ j ∈ Finset.Ioi i, S i j := by
  have e : ∀ i j, S i j = (if i < j then S i j else 0) + (if j < i then S i j else 0) :=
    fun i j => by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · subst h; simp [h0]
    · simp [h, h.not_gt]
  have e1 : ∑ i, ∑ j ∈ Finset.Ioi i, S i j = ∑ i, ∑ j, if i < j then S i j else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have e2 : ∑ i, ∑ j, (if j < i then S i j else 0) = ∑ i, ∑ j, if i < j then S i j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs]
  have e3 : ∑ i, ∑ j, S i j = ∑ i, ∑ j, (if i < j then S i j else 0) +
      ∑ i, ∑ j, (if j < i then S i j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => e i j
  rw [e1, e3, e2]; ring
section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {B f : ℝ → ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → ℝ → Ω → ℝ}
omit mΩ in
private lemma hie_Xeq {τ r : ℝ} (hr0 : 0 ≤ r) (hr : r < τ) {n : ℕ} (x : Fin n → ℝ) (i : Fin n)
    (ω : Ω) : hieX u τ x r.toNNReal i ω =
      ∫ y, heatKernel (τ - r) (x i - y) * u r.toNNReal y ω := by
  unfold hieX ha
  rw [Real.coe_toNNReal r hr0, ite_eq_right (by linarith)]
private lemma hie_uab (h : Sol B f P F u) (s : ℝ≥0) (y : ℝ) (ω : Ω) : |u s y ω| ≤ 1 := by
  rw [abs_of_nonneg (h.mem s y ω).1]; exact (h.mem s y ω).2
/-- the factors of a collision term -/
private noncomputable def hieg {Ω : Type*} (u : ℝ≥0 → ℝ → Ω → ℝ) (R a : ℝ) (s : ℝ≥0) {n : ℕ}
    (i j l : Fin n) (y : ℝ) (ω : Ω) : ℝ :=
  if l = i then heatKernel R (a - y) * (u s y ω * (1 - u s y ω)) else if l = j then 1 else u s y ω
variable (h : Sol B f P F u) {τ r : ℝ} (hr0 : 0 ≤ r) (hr : r < τ) {n : ℕ} (x : Fin n → ℝ)
  {G : Ω → ℝ} (hG : Measurable G) (hGb : ∀ ω, |G ω| ≤ 1)
include h hr0 hr hG hGb
private lemma hie_C1 :
    ∫ ω, G ω * ∏ i, hieX u τ x r.toNNReal i ω ∂P =
      PP (τ - r) (fun w => mom P G u r.toNNReal (cf w)) x := by
  have := h.prob
  simp_rw [hie_Xeq hr0 hr, mom, hie_cf]
  exact (hie_fub x (fun _ y ω => u r.toNNReal y ω) (fun _ => hie_umr h _)
    (fun _ y ω => hie_uab h _ y ω) G hG hGb).2.1
private lemma hie_C2 (hB : Measurable B) {C : ℝ} (hBb : ∀ z ∈ Icc (0 : ℝ) 1, |B z| ≤ C)
    (i : Fin n) :
    Integrable (fun ω => G ω * (hieP1 i (fun k => hieX u τ x r.toNNReal k ω) *
      hieA B u τ x r i ω)) P ∧
    ∫ ω, G ω * (hieP1 i (fun k => hieX u τ x r.toNNReal k ω) * hieA B u τ x r i ω) ∂P =
      PP (τ - r) (fun w => ∫ ω, G ω * (B (u r.toNNReal (w i) ω) *
        ((ce w i).map (fun x => u r.toNNReal x ω)).prod) ∂P) x ∧
    Integrable (fun w : Fin n → ℝ => (∏ l, heatKernel (τ - r) (x l - w l)) *
      ∫ ω, G ω * (B (u r.toNNReal (w i) ω) *
        ((ce w i).map (fun x => u r.toNNReal x ω)).prod) ∂P) := by
  have := h.prob
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hBb 0 (by simp))
  have key := hie_fub (P := P) (r := τ - r) x
    (fun l y ω => if l = i then B (u r.toNNReal y ω) else u r.toNNReal y ω) (fun l => by
      split_ifs
      · exact hB.comp (hie_umr h _)
      · exact hie_umr h _) (K := 1 + C) (fun l y ω => by
      split_ifs
      · linarith [hBb _ (h.mem r.toNNReal y ω)]
      · linarith [hie_uab h r.toNNReal y ω]) G hG hGb
  have e1 : ∀ ω, hieP1 i (fun k => hieX u τ x r.toNNReal k ω) * hieA B u τ x r i ω =
      ∏ l, ∫ y, heatKernel (τ - r) (x l - y) *
        (if l = i then B (u r.toNNReal y ω) else u r.toNNReal y ω) := fun ω => by
    rw [hie_p1]
    refine Finset.prod_congr rfl fun l _ => ?_
    split_ifs with hl
    · subst hl; rfl
    · exact hie_Xeq hr0 hr x l ω
  have e2 : ∀ (w : Fin n → ℝ) ω, B (u r.toNNReal (w i) ω) *
      ((ce w i).map (fun x => u r.toNNReal x ω)).prod =
      ∏ l, (if l = i then B (u r.toNNReal (w l) ω) else u r.toNNReal (w l) ω) := fun w ω => by
    rw [hie_ce, mul_comm, hie_p1]
    refine Finset.prod_congr rfl fun l _ => ?_
    split_ifs with hl
    · subst hl; rfl
    · rfl
  simp_rw [e1, e2]
  exact key
private lemma hie_C3 {i j : Fin n}
    (hij : i ≠ j) :
    Integrable (fun ω => G ω * (hieP2 i j (fun k => hieX u τ x r.toNNReal k ω) *
      hieC u τ x r i j ω)) P ∧
    ∫ ω, G ω * (hieP2 i j (fun k => hieX u τ x r.toNNReal k ω) * hieC u τ x r i j ω) ∂P =
      PP (τ - r) (fun w => heatKernel (τ - r) (x j - w i) * (mom P G u r.toNNReal (ce w j) -
        mom P G u r.toNNReal (cf (Function.update w j (w i))))) x := by
  have := h.prob
  have hR : 0 < τ - r := by linarith
  have hK0 : 0 ≤ 1 / √(τ - r) := by positivity
  have key := hie_fub (P := P) (r := τ - r) x
    (hieg u (τ - r) (x j) r.toNNReal i j) (fun l => by
      unfold hieg
      split_ifs
      · exact ((hk_cont _).measurable.comp (measurable_const.sub measurable_fst)).mul
          ((hie_umr h _).mul (measurable_const.sub (hie_umr h _)))
      · exact measurable_const
      · exact hie_umr h _) (K := 1 + 1 / √(τ - r)) (fun l y ω => by
      unfold hieg
      split_ifs
      · rw [abs_mul]
        have := mul_le_mul (hie_hks hR le_rfl (x j - y)) (hie_uu (h.mem r.toNNReal y ω))
          (abs_nonneg _) hK0
        linarith
      · rw [abs_one]; linarith
      · linarith [hie_uab h r.toNNReal y ω]) G hG hGb
  have e1 : ∀ ω, hieP2 i j (fun k => hieX u τ x r.toNNReal k ω) * hieC u τ x r i j ω =
      ∏ l, ∫ y, heatKernel (τ - r) (x l - y) * hieg u (τ - r) (x j) r.toNNReal i j l y ω :=
      fun ω => by
    unfold hieg
    rw [hie_p2 hij, hie_p1]
    refine Finset.prod_congr rfl fun l _ => ?_
    split_ifs with hl hl'
    · subst hl; unfold hieC; simp_rw [mul_assoc]
    · simp only [mul_one]; exact (hk_integral hR _).symm
    · exact hie_Xeq hr0 hr x l ω
  have e2 : ∀ (w : Fin n → ℝ), heatKernel (τ - r) (x j - w i) * (mom P G u r.toNNReal (ce w j) -
        mom P G u r.toNNReal (cf (Function.update w j (w i)))) =
        ∫ ω, G ω * ∏ l, hieg u (τ - r) (x j) r.toNNReal i j l (w l) ω ∂P := fun w => by
    have hum : ∀ l, Measurable fun ω => u r.toNNReal (w l) ω := fun l =>
      (h.adapted _ _).mono (F.le _) le_rfl
    have hQm : Measurable fun ω => hieP1 j (fun l => u r.toNNReal (w l) ω) := by
      unfold hieP1
      refine Finset.measurable_prod _ fun l _ => ?_
      split_ifs
      · exact measurable_const
      · exact hum l
    have hQb : ∀ ω, |hieP1 j (fun l => u r.toNNReal (w l) ω)| ≤ 1 := fun ω =>
      hie_P1_mem j fun l => h.mem _ _ _
    have i1 : Integrable (fun ω => G ω * hieP1 j (fun l => u r.toNNReal (w l) ω)) P :=
      Integrable.of_bound (hG.mul hQm).aestronglyMeasurable (1 * 1) (.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hGb ω) (hQb ω) (abs_nonneg _) zero_le_one)
    have i2 : Integrable (fun ω => G ω * (u r.toNNReal (w i) ω *
        hieP1 j (fun l => u r.toNNReal (w l) ω))) P :=
      Integrable.of_bound (hG.mul ((hum i).mul hQm)).aestronglyMeasurable (1 * (1 * 1))
        (.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (hGb ω) (mul_le_mul (hie_uab h _ _ _) (hQb ω) (abs_nonneg _) zero_le_one)
          (by positivity) zero_le_one)
    unfold mom
    simp_rw [cf_eq_cons (Function.update w j (w i)) j, ce_update, Function.update_self,
      Multiset.map_cons, Multiset.prod_cons, hie_ce]
    rw [← integral_sub i1 i2, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    have p := hie_p1 i (fun l => if l = j then 1 else u r.toNNReal (w l) ω)
      (heatKernel (τ - r) (x j - w i) * (u r.toNNReal (w i) ω * (1 - u r.toNNReal (w i) ω)))
    have p' := hie_p3 hij (fun l => u r.toNNReal (w l) ω)
    have p'' : ∏ l, hieg u (τ - r) (x j) r.toNNReal i j l (w l) ω =
        ∏ l, (if l = i then heatKernel (τ - r) (x j - w i) * (u r.toNNReal (w i) ω *
        (1 - u r.toNNReal (w i) ω)) else if l = j then 1 else u r.toNNReal (w l) ω) := by
      unfold hieg
      refine Finset.prod_congr rfl fun l _ => ?_
      by_cases hl : l = i
      · subst hl; rfl
      · rw [ite_eq_right hl, ite_eq_right hl]
    simp only [p'', ← p, ← p']
    ring
  simp_rw [e1, e2]
  exact ⟨key.1, key.2.1⟩
/-- the generator term as a heat average of moments -/
private lemma hie_C4 (hB : Measurable B) {C : ℝ} (hBb : ∀ z ∈ Icc (0 : ℝ) 1, |B z| ≤ C)
    :
    hieI P G B u τ x r = PP (τ - r) (fun w => ∑ i, ∫ ω, G ω * (B (u r.toNNReal (w i) ω) *
        ((ce w i).map (fun x => u r.toNNReal x ω)).prod) ∂P) x +
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, PP (τ - r) (fun w => heatKernel (τ - r) (x j - w i) *
        (mom P G u r.toNNReal (ce w j) -
          mom P G u r.toNNReal (cf (Function.update w j (w i))))) x := by
  have := h.prob
  have i2 : ∀ i j, Integrable (fun ω => G ω * (hieP2 i j (fun k => hieX u τ x r.toNNReal k ω) *
      hieC u τ x r i j ω)) P := fun i j => by
    by_cases hij : i = j
    · simp [hieP2, hij]
    · exact (hie_C3 h hr0 hr x hG hGb hij).1
  have e0 : hieI P G B u τ x r = ∫ ω, (∑ i, G ω * (hieP1 i (fun k => hieX u τ x r.toNNReal k ω) *
      hieA B u τ x r i ω) + (1 / 2) * ∑ i, ∑ j, G ω * (hieP2 i j
        (fun k => hieX u τ x r.toNNReal k ω) * hieC u τ x r i j ω)) ∂P := by
    unfold hieI
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [← Finset.mul_sum]
    ring
  rw [e0, integral_add (integrable_finsetSum _ fun i _ => (hie_C2 h hr0 hr x hG hGb hB hBb i).1)
    ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i2 i j).const_mul _),
    integral_finsetSum _ fun i _ => (hie_C2 h hr0 hr x hG hGb hB hBb i).1, integral_const_mul,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i2 i j]
  simp_rw [integral_finsetSum _ fun j _ => i2 _ j]
  congr 1
  · unfold PP
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => (hie_C2 h hr0 hr x hG hGb hB hBb i).2.2]
    exact Finset.sum_congr rfl fun i _ => (hie_C2 h hr0 hr x hG hGb hB hBb i).2.1
  · rw [hie_sym]
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
        (hie_C3 h hr0 hr x hG hGb (Finset.mem_Ioi.1 hj).ne).2
    · intro i; simp [hieP2]
    · intro i j
      refine integral_congr_ae (.of_forall fun ω => ?_)
      have a1 : hieP2 i j (fun k => hieX u τ x r.toNNReal k ω) =
          hieP2 j i (fun k => hieX u τ x r.toNNReal k ω) := by
        unfold hieP2; simp only [eq_comm (a := i) (b := j), or_comm]
      have a2 : hieC u τ x r i j ω = hieC u τ x r j i ω := by
        unfold hieC
        simp only [mul_comm (heatKernel (τ - r) (x i - _))]
      simp only [a1, a2]
omit h hr0 hr hG hGb
/-- Itô's formula up to the terminal time -/
private lemma hie_lim (hB : Measurable B) {C : ℝ} (hBb : ∀ z ∈ Icc (0 : ℝ) 1, |B z| ≤ C)
    (h : Sol B f P F u) {n : ℕ} (x : Fin n → ℝ) {a τ : ℝ≥0}
    (haτ : a < τ) {G : Ω → ℝ} (hG : Measurable[F a] G) (hGb : ∀ ω, |G ω| ≤ 1)
    (hI : IntervalIntegrable (hieI P G B u τ x) volume a τ) :
    (∫ ω, G ω * ∏ i, u τ (x i) ω ∂P) - ∫ ω, G ω * ∏ i, hieX u τ x a i ω ∂P =
      ∫ r in (a : ℝ)..τ, hieI P G B u τ x r := by
  have := h.prob
  have haτ' : (a : ℝ) < τ := NNReal.coe_lt_coe.2 haτ
  have : (𝓝[Ico a τ] τ).NeBot := right_nhdsWithin_Ico_neBot haτ
  have hGm : Measurable G := hG.mono (F.le a) le_rfl
  have hXτ : ∀ i ω, hieX u τ x τ i ω = u τ (x i) ω := fun i ω => by simp [hieX, ha]
  have l1 : Tendsto (fun b : ℝ≥0 => ∫ ω, G ω * ∏ i, hieX u τ x b i ω ∂P) (𝓝[Ico a τ] τ)
      (𝓝 (∫ ω, G ω * ∏ i, u τ (x i) ω ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun b => (hGm.mul (Finset.measurable_prod _ fun i _ =>
        hie_Xm h τ x b i)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with b hb
      refine Eventually.of_forall fun ω => ?_
      have hm := fun i => hie_Xmem h x (NNReal.coe_le_coe.2 hb.2.le) i ω
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => (hm i).1)]
      exact (mul_le_mul (hGb ω) (Finset.prod_le_one₀ (fun i _ => (hm i).1) fun i _ => (hm i).2)
        (Finset.prod_nonneg fun i _ => (hm i).1) zero_le_one).trans (one_mul 1).le
    · refine .of_forall fun ω => tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ => ?_)
      have hc := ha_field_cont (g := fun s y => u s y ω) (h.cont ω) (fun s y => h.mem s y ω) τ
        (x i) τ (le_refl (τ : ℝ))
      rw [← hXτ i ω]
      exact hc.mono_left (nhdsWithin_mono _ fun s hs => NNReal.coe_le_coe.2 hs.2.le)
  have l2 : Tendsto (fun b : ℝ≥0 => ∫ r in (a : ℝ)..b, hieI P G B u τ x r) (𝓝[Ico a τ] τ)
      (𝓝 (∫ r in (a : ℝ)..τ, hieI P G B u τ x r)) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc
      (τ : ℝ) right_mem_uIcc
    refine hc.tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(NNReal.continuous_coe.tendsto τ).mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with b hb
    rw [uIcc_of_le haτ'.le]
    exact ⟨NNReal.coe_le_coe.2 hb.1, NNReal.coe_le_coe.2 hb.2.le⟩
  refine tendsto_nhds_unique (l1.sub_const _) (l2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (hie_ito hB hBb h x hb.1 (NNReal.coe_lt_coe.2 hb.2) hG hGb).symm
end

private lemma hie_sum {n : ℕ} {t : ℝ} (ht : 0 < t) {g p : ℝ → ℝ} {q : Fin n → Fin n → ℝ → ℝ}
    (I1 : IntervalIntegrable p volume 0 t) (I2 : ∀ i j, IntervalIntegrable (q i j) volume 0 t)
    (hJ : ∀ s ∈ Ioo 0 t, g s = p s + ∑ i, ∑ j ∈ Finset.Ioi i, q i j s) :
    IntervalIntegrable g volume 0 t ∧ ∫ s in (0 : ℝ)..t, g s =
      (∫ s in (0 : ℝ)..t, p s) + ∑ i, ∑ j ∈ Finset.Ioi i, ∫ s in (0 : ℝ)..t, q i j s := by
  have I3 : ∀ i : Fin n, IntervalIntegrable (fun s => ∑ j ∈ Finset.Ioi i, q i j s) volume 0 t := by
    intro i
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (Finset.Ioi i) fun j _ => I2 i j
  have I4 : IntervalIntegrable (fun s => ∑ i, ∑ j ∈ Finset.Ioi i, q i j s) volume 0 t := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun i _ => I3 i
  have I5 := I1.add I4
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le] at I5 ⊢
    exact I5.congr_fun (fun s hs => (hJ s hs).symm) measurableSet_Ioo
  · simp_rw [← intervalIntegral.integral_finsetSum fun j _ => I2 _ j]
    rw [← intervalIntegral.integral_finsetSum fun i _ => I3 i,
      ← intervalIntegral.integral_add I1 I4]
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs => hJ s hs
section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {B f : ℝ → ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → ℝ → Ω → ℝ}
private lemma hie_jm (h : Sol B f P F u) (s₀ : ℝ≥0) {n : ℕ} (l : Fin n) :
    Measurable fun q : (ℝ × (Fin n → ℝ)) × Ω => u (s₀ + q.1.1.toNNReal) (q.1.2 l) q.2 :=
  (hie_um h).comp (f := fun q : (ℝ × (Fin n → ℝ)) × Ω => ((s₀ + q.1.1.toNNReal, q.1.2 l), q.2))
    (((measurable_const.add (measurable_real_toNNReal.comp
      (measurable_fst.comp measurable_fst))).prodMk
      ((measurable_pi_apply l).comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
private lemma hie_jQ (h : Sol B f P F u) (s₀ : ℝ≥0) {n : ℕ} (j : Fin n) :
    Measurable fun q : (ℝ × (Fin n → ℝ)) × Ω =>
      hieP1 j (fun l => u (s₀ + q.1.1.toNNReal) (q.1.2 l) q.2) := by
  unfold hieP1
  refine Finset.measurable_prod _ fun l _ => ?_
  split_ifs
  · exact measurable_const
  · exact hie_jm h s₀ l
private lemma hie_im [IsProbabilityMeasure P] {G : Ω → ℝ} (hG : Measurable G)
    (hGb : ∀ ω, |G ω| ≤ 1) {n : ℕ} {g : (ℝ × (Fin n → ℝ)) × Ω → ℝ} (hg : Measurable g) {K : ℝ}
    (hK : ∀ q, |g q| ≤ K) : (Measurable fun p : ℝ × (Fin n → ℝ) => ∫ ω, G ω * g (p, ω) ∂P) ∧
      ∀ p, |∫ ω, G ω * g (p, ω) ∂P| ≤ K := by
  refine ⟨((hG.comp measurable_snd).mul hg).stronglyMeasurable.integral_prod_right'.measurable,
    fun p => ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := K) (.of_forall fun ω => ?_)).trans
    (by simp)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (hGb ω) (hK _) (abs_nonneg _) zero_le_one).trans (one_mul K).le
private lemma hie_I1 (h : Sol B f P F u) (hB : Measurable B) {C : ℝ}
    (hBb : ∀ z ∈ Icc (0 : ℝ) 1, |B z| ≤ C)
    {G : Ω → ℝ} (hGm : Measurable G) (hGb : ∀ ω, |G ω| ≤ 1) (s₀ : ℝ≥0) {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun s => PP (t - s) (fun w => ∑ i, ∫ ω, G ω *
      (B (u (s₀ + s.toNNReal) (w i) ω) *
        ((ce w i).map (fun x => u (s₀ + s.toNNReal) x ω)).prod) ∂P) x) volume 0 t := by
  have := h.prob
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hBb 0 (by simp))
  have m1 := fun i : Fin n => hie_im (P := P) hGm hGb (K := C * 1)
    (g := fun q : (ℝ × (Fin n → ℝ)) × Ω => B (u (s₀ + q.1.1.toNNReal) (q.1.2 i) q.2) *
      hieP1 i (fun l => u (s₀ + q.1.1.toNNReal) (q.1.2 l) q.2))
    ((hB.comp (hie_jm h s₀ i)).mul (hie_jQ h s₀ i)) (fun q => by
      rw [abs_mul]
      exact mul_le_mul (hBb _ (h.mem _ _ _)) (hie_P1_mem i fun l => h.mem _ _ _)
        (abs_nonneg _) hC0)
  refine PP_src_intble (φ := fun s w => ∑ i, ∫ ω, G ω * (B (u (s₀ + s.toNNReal) (w i) ω) *
      ((ce w i).map (fun x => u (s₀ + s.toNNReal) x ω)).prod) ∂P) ?_ (C := n * (C * 1))
      (fun s w => ?_) t ht.le x
  · simp_rw [hie_ce]
    exact Finset.measurable_sum _ fun i _ => (m1 i).1
  · simp_rw [hie_ce]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_card_nsmul _ _ _ fun i _ => (m1 i).2 (s, w)).trans (by simp)
private lemma hie_I2 (h : Sol B f P F u)
    {G : Ω → ℝ} (hGm : Measurable G) (hGb : ∀ ω, |G ω| ≤ 1) (s₀ : ℝ≥0) {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (i j : Fin n) :
    IntervalIntegrable (fun s => PP (t - s) (fun w =>
      heatKernel (t - s) (x j - w i) * (mom P G u (s₀ + s.toNNReal) (ce w j) -
        mom P G u (s₀ + s.toNNReal) (cf (Function.update w j (w i))))) x) volume 0 t := by
  have := h.prob
  have m2 := fun j : Fin n => hie_im (P := P) hGm hGb (K := 1)
    (g := fun q : (ℝ × (Fin n → ℝ)) × Ω =>
      hieP1 j (fun l => u (s₀ + q.1.1.toNNReal) (q.1.2 l) q.2))
    (hie_jQ h s₀ j) (fun q => hie_P1_mem j fun l => h.mem _ _ _)
  have m3 := fun i j : Fin n => hie_im (P := P) hGm hGb (K := 1 * 1)
    (g := fun q : (ℝ × (Fin n → ℝ)) × Ω => u (s₀ + q.1.1.toNNReal) (q.1.2 i) q.2 *
      hieP1 j (fun l => u (s₀ + q.1.1.toNNReal) (q.1.2 l) q.2))
    ((hie_jm h s₀ i).mul (hie_jQ h s₀ j)) (fun q => by
      rw [abs_mul]
      exact mul_le_mul (hie_uab h _ _ _) (hie_P1_mem j fun l => h.mem _ _ _)
        (abs_nonneg _) zero_le_one)
  refine PP_col_intble (φ := fun s w => mom P G u (s₀ + s.toNNReal) (ce w j) -
      mom P G u (s₀ + s.toNNReal) (cf (Function.update w j (w i)))) ?_ (C := 1 + 1 * 1)
      (fun s w => ?_) t ht.le x i j
  · unfold mom
    simp_rw [fun w : Fin n → ℝ => cf_eq_cons (Function.update w j (w i)) j, ce_update,
      Function.update_self, Multiset.map_cons, Multiset.prod_cons, hie_ce]
    exact (m2 j).1.sub (m3 i j).1
  · unfold mom
    simp_rw [fun w : Fin n → ℝ => cf_eq_cons (Function.update w j (w i)) j, ce_update,
      Function.update_self, Multiset.map_cons, Multiset.prod_cons, hie_ce]
    exact (abs_sub _ _).trans (add_le_add ((m2 j).2 (s, w)) ((m3 i j).2 (s, w)))
end
private theorem hier_of_sol {Ω : Type*} [mΩ : MeasurableSpace Ω] {B f : ℝ → ℝ} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → ℝ → Ω → ℝ} (hB : Measurable B) {C : ℝ}
    (hBb : ∀ z ∈ Icc (0 : ℝ) 1, |B z| ≤ C) (h : Sol B f P F u) (s₀ : ℝ≥0) (G : Ω → ℝ)
    (hG : Measurable[F s₀] G) (hGb : ∀ ω, |G ω| ≤ 1) (T : ℝ) :
    Hier T (fun r L => mom P G u (s₀ + r.toNNReal) L)
      (fun _ r w => ∑ i, ∫ ω, G ω * (B (u (s₀ + r.toNNReal) (w i) ω) *
        ((ce w i).map (fun x => u (s₀ + r.toNNReal) x ω)).prod) ∂P) := by
  intro n x t ht _
  have := h.prob
  have hGm : Measurable G := hG.mono (F.le s₀) le_rfl
  set τ : ℝ≥0 := s₀ + t.toNNReal with hτdef
  have hτ : (τ : ℝ) = s₀ + t := by rw [hτdef, NNReal.coe_add, Real.coe_toNNReal t ht.le]
  have hs₀ : (0 : ℝ) ≤ s₀ := s₀.2
  have haτ : s₀ < τ := by rw [← NNReal.coe_lt_coe, hτ]; linarith
  obtain ⟨I4, e4⟩ := hie_sum (g := fun s => hieI P G B u τ x (s₀ + s)) ht
      (hie_I1 h hB hBb hGm hGb s₀ x ht) (hie_I2 h hGm hGb s₀ x ht) fun s hs => by
    have e := hie_C4 h (τ := τ) (r := s₀ + s) (by linarith [hs.1])
      (by rw [hτ]; linarith [hs.2]) x hGm hGb hB hBb
    have e1 : (τ : ℝ) - (s₀ + s) = t - s := by rw [hτ]; ring
    have e2 : ((s₀ : ℝ) + s).toNNReal = s₀ + s.toNNReal := by
      rw [Real.toNNReal_add hs₀ hs.1.le, Real.toNNReal_coe]
    rw [e1, e2] at e
    exact e
  have I5 : IntervalIntegrable (hieI P G B u τ x) volume s₀ τ := by
    have e := I4.comp_add_left (-(s₀ : ℝ))
    simp only [add_neg_cancel_left, sub_neg_eq_add, zero_add] at e
    have e' : t + (s₀ : ℝ) = τ := by rw [hτ, add_comm]
    rwa [e'] at e
  have key := hie_lim hB hBb h x haτ hG hGb I5
  have e1 : ∫ r in (s₀ : ℝ)..τ, hieI P G B u τ x r =
      ∫ s in (0 : ℝ)..t, hieI P G B u τ x (s₀ + s) := by
    rw [intervalIntegral.integral_comp_add_left (fun r => hieI P G B u τ x r), ← hτ, add_zero]
  have e2 : ∫ ω, G ω * ∏ i, hieX u τ x s₀ i ω ∂P =
      PP t (fun w => mom P G u (s₀ + (0 : ℝ).toNNReal) (cf w)) x := by
    have e := hie_C1 h (τ := τ) (r := s₀) hs₀ (NNReal.coe_lt_coe.2 haτ) x hGm hGb
    have e' : (τ : ℝ) - s₀ = t := by rw [hτ]; ring
    rw [Real.toNNReal_coe, e'] at e
    rw [e, Real.toNNReal_zero, add_zero]
  have e3 : ∫ ω, G ω * ∏ i, u τ (x i) ω ∂P = mom P G u τ (cf x) := by
    unfold mom; simp_rw [hie_cf]
  rw [e1, e2, e3, e4] at key
  change mom P G u τ (cf x) = _
  rw [add_assoc]
  exact (sub_eq_iff_eq_add'.1 key)

/-! ### Comparison with a bounded potential -/

section CMPA

private lemma cmpa_def {n : ℕ} (r : ℝ) (ψ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    PP r ψ x = ∫ w : Fin n → ℝ, (∏ i, heatKernel r (x i - w i)) * ψ w := rfl
attribute [local irreducible] PP

/-- integrated Grönwall inequality for `f' ≥ -Q f` with `f = c + ∫ a` -/
private lemma cmpa_scal {a : ℝ → ℝ} {t Q c : ℝ} (ht : 0 ≤ t) (ha : IntervalIntegrable a volume 0 t)
    (h : ∀ s ∈ Ioo 0 t, 0 ≤ a s + Q * ((∫ r in (0 : ℝ)..s, a r) + c)) :
    c ≤ Real.exp (Q * t) * ((∫ r in (0 : ℝ)..t, a r) + c) := by
  have hf : AbsolutelyContinuousOnInterval (fun s => Real.exp (Q * s)) 0 t :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hg : AbsolutelyContinuousOnInterval ((fun s => ∫ r in (0 : ℝ)..s, a r) + fun _ => c) 0 t :=
    (ha.absolutelyContinuousOnInterval_intervalIntegral (by simp)).add
      (ContDiffOn.absolutelyContinuousOnInterval (by fun_prop))
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = (fun s => ∫ r in (0 : ℝ)..s, a r) + fun _ => c := ⟨_, rfl⟩
  have hGs : ∀ s, G s = (∫ r in (0 : ℝ)..s, a r) + c := fun s => by rw [hG]; rfl
  rw [← hG] at hg
  have h1 := hf.integral_deriv_mul_eq_sub hg
  have h2 : 0 ≤ ∫ x in (0 : ℝ)..t, deriv (fun s => Real.exp (Q * s)) x * G x +
      Real.exp (Q * x) * deriv G x := by
    rw [intervalIntegral.integral_of_le ht, ← restrict_Ioo_eq_restrict_Ioc]
    refine setIntegral_nonneg_of_ae_restrict ((ae_restrict_iff' measurableSet_Ioo).2 ?_)
    filter_upwards [ha.ae_hasDerivAt_integral] with s hs hst
    have h3 := hs (by rw [uIcc_of_le ht]; exact Ioo_subset_Icc_self hst) 0 (by simp)
    have h4 : deriv G s = a s := by
      rw [hG]
      simpa using (h3.add (hasDerivAt_const s c)).deriv
    have h5 : deriv (fun s => Real.exp (Q * s)) s = Real.exp (Q * s) * Q := by
      simpa using (((hasDerivAt_id s).const_mul Q).exp).deriv
    rw [h4, h5, hGs]
    have := mul_nonneg (Real.exp_pos (Q * s)).le (h s hst)
    simp only [Pi.zero_apply]
    linarith
  rw [h1, hGs, hGs] at h2
  simp only [intervalIntegral.integral_same, mul_zero, Real.exp_zero] at h2
  linarith

/-- measurability of the source term in space -/
private lemma cmpa_Imeas {n : ℕ} {φ : ℝ → (Fin n → ℝ) → ℝ}
    (hφ : Measurable fun p : ℝ × (Fin n → ℝ) => φ p.1 p.2) (s : ℝ) :
    Measurable fun w => ∫ r in (0 : ℝ)..s, PP (s - r) (φ r) w := by
  have h : Measurable fun p : (Fin n → ℝ) × ℝ => PP (s - p.2) (φ p.2) p.1 :=
    (PP_meas hφ).comp (by fun_prop : Measurable fun p : (Fin n → ℝ) × ℝ => (s - p.2, p.2, p.1))
  have h' := h.stronglyMeasurable
  have h1 : Measurable fun w => ∫ r in Ioc 0 s, PP (s - r) (φ r) w :=
    (h'.integral_prod_right' (ν := volume.restrict (Ioc 0 s))).measurable
  have h2 : Measurable fun w => ∫ r in Ioc s 0, PP (s - r) (φ r) w :=
    (h'.integral_prod_right' (ν := volume.restrict (Ioc s 0))).measurable
  exact h1.sub h2

private lemma cmpa_Ibd {n : ℕ} {φ : ℝ → (Fin n → ℝ) → ℝ} {D : ℝ} (hD : ∀ s w, |φ s w| ≤ D)
    {s : ℝ} (hs : 0 ≤ s) (w : Fin n → ℝ) : |∫ r in (0 : ℝ)..s, PP (s - r) (φ r) w| ≤ D * s := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := D)
    (f := fun r => PP (s - r) (φ r) w) (fun r hr => by
      rw [uIoc_of_le hs] at hr
      exact PP_abs_le (by linarith [hr.2]) ((abs_nonneg _).trans (hD 0 w)) (hD r) w)
  simpa [abs_of_nonneg hs] using this

/-- semigroup property of the source term -/
private lemma cmpa_fub {n : ℕ} {φ : ℝ → (Fin n → ℝ) → ℝ}
    (hφ : Measurable fun p : ℝ × (Fin n → ℝ) => φ p.1 p.2) {D : ℝ} (hD : ∀ s w, |φ s w| ≤ D)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (x : Fin n → ℝ) :
    PP (t - s) (fun w => ∫ r in (0 : ℝ)..s, PP (s - r) (φ r) w) x =
      ∫ r in (0 : ℝ)..s, PP (t - r) (φ r) x := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 x)
  have hK : Integrable (fun w : Fin n → ℝ => ∏ i, heatKernel (t - s) (x i - w i)) := by
    simpa using
      PP_integrable (sub_pos.2 hst) (ψ := fun _ => 1) measurable_const (C := 1) (by simp) x
  have hm : Measurable fun p : (Fin n → ℝ) × ℝ => PP (s - p.2) (φ p.2) p.1 :=
    (PP_meas hφ).comp (by fun_prop : Measurable fun p : (Fin n → ℝ) × ℝ => (s - p.2, p.2, p.1))
  have hI : Integrable (Function.uncurry fun (w : Fin n → ℝ) (r : ℝ) =>
      (∏ i, heatKernel (t - s) (x i - w i)) * PP (s - r) (φ r) w)
      (volume.prod (volume.restrict (Ioo 0 s))) := by
    have h1 := (hK.mul_prod (integrable_const (1 : ℝ) (μ := volume.restrict (Ioo 0 s))))
    refine (h1.mul_bdd (c := D) hm.aestronglyMeasurable ?_).congr
      (Eventually.of_forall fun p => by simp [Function.uncurry])
    have h2 : ∀ᵐ p ∂((volume : Measure (Fin n → ℝ)).prod (volume.restrict (Ioo 0 s))),
        p.2 ∈ Ioo 0 s := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h2] with p hp
    exact PP_abs_le (by linarith [hp.2]) hD0 (hD p.2) p.1
  have h0 : ∀ (F : ℝ → ℝ), ∫ r in (0 : ℝ)..s, F r = ∫ r in Ioo 0 s, F r := fun F => by
    rw [intervalIntegral.integral_of_le hs.le, restrict_Ioo_eq_restrict_Ioc]
  rw [h0]
  have h3 : PP (t - s) (fun w => ∫ r in (0 : ℝ)..s, PP (s - r) (φ r) w) x =
      ∫ w : Fin n → ℝ, ∫ r in Ioo 0 s,
        (∏ i, heatKernel (t - s) (x i - w i)) * PP (s - r) (φ r) w := by
    rw [cmpa_def]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [h0]
    rw [integral_const_mul]
  rw [h3, integral_integral_swap hI]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have h4 := PP_comp (sub_pos.2 hst) (sub_pos.2 hr.2) (ψ := φ r)
    (hφ.comp (by fun_prop : Measurable fun w : Fin n → ℝ => (r, w))) (hD r) x
  rw [sub_add_sub_cancel, cmpa_def (t - s)] at h4
  exact h4

/-- one improvement step for the negative part -/
private lemma cmpa_step {n : ℕ} {T : ℝ} {φ : ℝ → (Fin n → ℝ) → ℝ}
    (hφ : Measurable fun p : ℝ × (Fin n → ℝ) => φ p.1 p.2) {D : ℝ} (hD : ∀ s w, |φ s w| ≤ D)
    {y0 : (Fin n → ℝ) → ℝ} (hy0m : Measurable y0) (hy0b : ∀ w, |y0 w| ≤ D) (hy0 : ∀ w, 0 ≤ y0 w)
    {Q K : ℝ} (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (h : ∀ s w, 0 < s → s ≤ T →
      -(Q * K) ≤ φ s w + Q * (PP s y0 w + ∫ r in (0 : ℝ)..s, PP (s - r) (φ r) w))
    (t : ℝ) (x : Fin n → ℝ) (ht : 0 < t) (htT : t ≤ T) :
    -(K * (1 - Real.exp (-(Q * T)))) ≤ PP t y0 x + ∫ r in (0 : ℝ)..t, PP (t - r) (φ r) x := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 x)
  have hp0 : 0 ≤ PP t y0 x := by
    have := PP_mono ht.le (ψ := fun _ => 0) measurable_const hy0m (C := D) (by simpa using hD0)
      hy0b hy0 x
    rwa [PP_const ht] at this
  have key := cmpa_scal (a := fun r => PP (t - r) (φ r) x) (Q := Q) (c := PP t y0 x + K) ht.le
    (PP_src_intble hφ hD t ht.le x) (fun s hs => by
      have hts : 0 < t - s := sub_pos.2 hs.2
      have m1 : Measurable (φ s) := hφ.comp (by fun_prop : Measurable fun w : Fin n → ℝ => (s, w))
      have m2 : Measurable (PP s y0) :=
        (PP_meas (φ := fun _ => y0) (hy0m.comp measurable_snd)).comp
          (by fun_prop : Measurable fun w : Fin n → ℝ => (s, (0 : ℝ), w))
      have m3 := cmpa_Imeas hφ s
      have b2 : ∀ w, |PP s y0 w| ≤ D := fun w => PP_abs_le hs.1.le hD0 hy0b w
      have b3 : ∀ w, _ ≤ D * s := cmpa_Ibd hD hs.1.le
      have i1 := PP_integrable hts m1 (hD s) x
      have i2 := PP_integrable hts m2 b2 x
      have i3 := PP_integrable hts m3 b3 x
      have e1 : PP (t - s) (fun w => φ s w +
          Q * (PP s y0 w + ∫ r in (0 : ℝ)..s, PP (s - r) (φ r) w)) x =
          PP (t - s) (φ s) x + Q * (PP t y0 x + ∫ r in (0 : ℝ)..s, PP (t - r) (φ r) x) := by
        have e2 := PP_comp hts hs.1 hy0m hy0b x
        rw [sub_add_cancel] at e2
        rw [← cmpa_fub hφ hD hs.1 hs.2 x, ← e2]
        simp only [cmpa_def (t - s)]
        rw [← integral_add i2 i3, ← integral_const_mul]
        refine Eq.trans ?_ (integral_add i1 ((i2.add i3).const_mul Q))
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        ring
      have e3 := PP_mono hts.le (ψ := fun _ => -(Q * K)) measurable_const
        (m1.add ((m2.add m3).const_mul Q)) (C := D + Q * (D + D * s) + Q * K) (fun w => by
          rw [abs_neg, abs_of_nonneg (by positivity)]
          have := mul_nonneg hD0 hs.1.le
          have := mul_nonneg hQ (add_nonneg hD0 this)
          linarith) (fun w => by
          have a1 := abs_add_le (φ s w) (Q * (PP s y0 w + ∫ r in (0 : ℝ)..s, PP (s - r) (φ r) w))
          have a2 := abs_add_le (PP s y0 w) (∫ r in (0 : ℝ)..s, PP (s - r) (φ r) w)
          rw [abs_mul, abs_of_nonneg hQ] at a1
          have a3 := mul_le_mul_of_nonneg_left (a2.trans (add_le_add (b2 w) (b3 w))) hQ
          have := mul_nonneg hQ hK
          exact a1.trans (by linarith [hD s w])) (fun w => h s w hs.1 (hs.2.le.trans htT)) x
      rw [PP_const hts] at e3
      have e4 := e3.trans_eq e1
      linarith)
  have h1 : Real.exp (-(Q * t)) * (PP t y0 x + K) ≤
      (∫ r in (0 : ℝ)..t, PP (t - r) (φ r) x) + (PP t y0 x + K) := by
    have := mul_le_mul_of_nonneg_left key (Real.exp_pos (-(Q * t))).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
  have h2 : Real.exp (-(Q * T)) ≤ Real.exp (-(Q * t)) :=
    Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left htT hQ])
  have h3 := mul_le_mul_of_nonneg_right h2 hK
  have h4 := mul_nonneg (Real.exp_pos (-(Q * t))).le hp0
  linarith

private theorem cmp_bdd {n : ℕ} {T : ℝ} (z : ℝ → (Fin n → ℝ) → ℝ) (z0 : (Fin n → ℝ) → ℝ)
    (g : ℝ → (Fin n → ℝ) → ℝ) (q : (Fin n → ℝ) → ℝ) (e : ℝ → (Fin n → ℝ) → ℝ) (C Q E : ℝ)
    (hzm : Measurable fun p : ℝ × (Fin n → ℝ) => z p.1 p.2) (hz0m : Measurable z0)
    (hgm : Measurable fun p : ℝ × (Fin n → ℝ) => g p.1 p.2) (hqm : Measurable q)
    (hzb : ∀ s w, |z s w| ≤ C) (hz0b : ∀ w, |z0 w| ≤ C) (hgb : ∀ s w, |g s w| ≤ C)
    (hq0 : ∀ w, 0 ≤ q w) (hqb : ∀ w, q w ≤ Q)
    (hz0 : ∀ w, 0 ≤ z0 w) (hg : ∀ s w, 0 < s → s ≤ T → 0 ≤ g s w)
    (he : ∀ s w, 0 < s → s ≤ T → |e s w| ≤ E)
    (eq : ∀ t x, 0 < t → t ≤ T → z t x = PP t z0 x +
      (∫ s in (0 : ℝ)..t, PP (t - s) (fun w => g s w - q w * z s w) x) + e t x) :
    ∀ t x, 0 < t → t ≤ T → -(2 * E) ≤ z t x := by
  intro t x ht htT
  have hE : 0 ≤ E := (abs_nonneg _).trans (he t x ht htT)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hz0b x)
  have hQ : 0 ≤ Q := (hq0 x).trans (hqb x)
  set φ : ℝ → (Fin n → ℝ) → ℝ := fun s w => g s w - q w * z s w with hφd
  have hφ : Measurable fun p : ℝ × (Fin n → ℝ) => φ p.1 p.2 :=
    hgm.sub ((hqm.comp measurable_snd).mul hzm)
  have hD : ∀ s w, |φ s w| ≤ C + Q * C + E := fun s w => by
    have h1 := abs_sub (g s w) (q w * z s w)
    rw [abs_mul, abs_of_nonneg (hq0 w)] at h1
    have h2 := mul_le_mul (hqb w) (hzb s w) (abs_nonneg _) hQ
    exact h1.trans (by linarith [hgb s w])
  have hQC := mul_nonneg hQ hC
  have hy0m : Measurable fun w => z0 w + E := hz0m.add_const E
  have hy0b : ∀ w, |z0 w + E| ≤ C + Q * C + E := fun w => by
    have := abs_add_le (z0 w) E
    rw [abs_of_nonneg hE] at this
    linarith [hz0b w]
  have hy : ∀ s w, 0 < s → s ≤ T → PP s (fun w => z0 w + E) w +
      ∫ r in (0 : ℝ)..s, PP (s - r) (φ r) w = z s w - e s w + E := fun s w hs hsT => by
    have h1 : PP s (fun w => z0 w + E) w = PP s z0 w + E := by
      have i1 := PP_integrable hs hz0m hz0b w
      have i2 := PP_integrable hs (ψ := fun _ => E) measurable_const (C := |E|) (fun _ => le_rfl) w
      have h2 := PP_const hs E w
      conv_rhs => rw [← h2]
      rw [cmpa_def, cmpa_def, cmpa_def, ← integral_add i1 i2]
      exact integral_congr_ae (Eventually.of_forall fun w => mul_add _ _ _)
    rw [h1, eq s w hs hsT]
    ring
  have hρ0 : 0 ≤ 1 - Real.exp (-(Q * T)) := by
    have : Real.exp (-(Q * T)) ≤ 1 := Real.exp_le_one_iff.2 (by
      linarith [mul_nonneg hQ (ht.le.trans htT)])
    linarith
  have hρ1 : 1 - Real.exp (-(Q * T)) < 1 := by linarith [Real.exp_pos (-(Q * T))]
  have main : ∀ k : ℕ, ∀ s w, 0 < s → s ≤ T →
      -((C + E) * (1 - Real.exp (-(Q * T))) ^ k) ≤ z s w - e s w + E := by
    intro k
    induction k with
    | zero =>
      intro s w hs hsT
      have h1 := abs_le.1 (hzb s w)
      have h2 := abs_le.1 (he s w hs hsT)
      simp only [pow_zero]
      linarith
    | succ k ih =>
      intro s w hs hsT
      have hK : 0 ≤ (C + E) * (1 - Real.exp (-(Q * T))) ^ k := by positivity
      rw [← hy s w hs hsT, pow_succ, ← mul_assoc]
      refine cmpa_step hφ hD hy0m hy0b (fun w => add_nonneg (hz0 w) hE) hQ hK
        (fun s w hs hsT => ?_) s w hs hsT
      rw [hy s w hs hsT]
      have h1 := mul_le_mul_of_nonneg_left (ih s w hs hsT) (sub_nonneg.2 (hqb w))
      have h2 := mul_nonneg (hq0 w) (sub_nonneg.2 (abs_le.1 (he s w hs hsT)).2)
      have h3 := mul_nonneg (hq0 w) hK
      have h4 := hg s w hs hsT
      simp only [hφd]
      linarith
  have hlim : Tendsto (fun k : ℕ => -((C + E) * (1 - Real.exp (-(Q * T))) ^ k)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul (C + E)).neg
  have h1 := le_of_tendsto' hlim fun k => main k t x ht htT
  have h2 := abs_le.1 (he t x ht htT)
  linarith
end CMPA

/-! ### Uniform continuity -/

private noncomputable def cmpuH {n : ℕ} (a b : Fin n → ℝ → ℝ) (i j : Fin n) (y : ℝ) : ℝ :=
  (if j < i then a j y else 1) * (if i < j then b j y else 1) *
    (if i = j then |a j y - b j y| else 1)

private lemma cmpu_tele {n : ℕ} (a b : Fin n → ℝ → ℝ) (ha : ∀ i y, 0 ≤ a i y)
    (hb : ∀ i y, 0 ≤ b i y) (w : Fin n → ℝ) :
    |∏ i, a i (w i) - ∏ i, b i (w i)| ≤ ∑ i, ∏ j, cmpuH a b i j (w j) := by
  have h := Finset.prod_add_ordered Finset.univ (fun i => b i (w i))
    (fun i => a i (w i) - b i (w i))
  simp only [add_sub_cancel] at h
  rw [h, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => le_of_eq ?_)
  simp only [cmpuH, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.prod_filter, ← Finset.prod_filter, abs_mul, abs_mul,
    abs_of_nonneg (Finset.prod_nonneg fun j _ => ha j _),
    abs_of_nonneg (Finset.prod_nonneg fun j _ => hb j _)]
  ring

private lemma cmpuH_integrable {n : ℕ} (a b : Fin n → ℝ → ℝ) (ha : ∀ i, Integrable (a i))
    (hb : ∀ i, Integrable (b i)) (i j : Fin n) : Integrable (cmpuH a b i j) := by
  unfold cmpuH
  rcases lt_trichotomy i j with h | h | h
  · simpa [h, h.not_gt, h.ne] using hb j
  · subst h; simpa using ((ha i).sub (hb i)).abs
  · simpa [h, h.not_gt, h.ne'] using ha j

private lemma cmpuH_integral {n : ℕ} (a b : Fin n → ℝ → ℝ) (ha : ∀ i, ∫ y, a i y = 1)
    (hb : ∀ i, ∫ y, b i y = 1) (i : Fin n) :
    ∏ j, ∫ y, cmpuH a b i j y = ∫ y, |a i y - b i y| := by
  rw [Finset.prod_eq_single i]
  · simp [cmpuH]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · simpa [cmpuH, h, h.not_gt, h.ne'] using ha j
    · simpa [cmpuH, h, h.not_gt, h.ne] using hb j
  · simp

private lemma cmpu_prod_integrable {n : ℕ} {r : ℝ} (x : Fin n → ℝ) :
    Integrable (fun w : Fin n → ℝ => ∏ i, heatKernel r (x i - w i)) :=
  Integrable.fintype_prod (f := fun i y => heatKernel r (x i - y)) fun i => hk_integrable r (x i)

/-- `L¹` modulus of the product kernel -/
private lemma cmpu_L1 {n : ℕ} {r : ℝ} (hr : 0 < r) (x x' : Fin n → ℝ) :
    ∫ w : Fin n → ℝ, |∏ i, heatKernel r (x i - w i) - ∏ i, heatKernel r (x' i - w i)| ≤
      ∑ i, min 2 (|x i - x' i| / Real.sqrt r) := by
  set a : Fin n → ℝ → ℝ := fun i y => heatKernel r (x i - y)
  set b : Fin n → ℝ → ℝ := fun i y => heatKernel r (x' i - y)
  have hai : ∀ i, Integrable (a i) := fun i => hk_integrable r (x i)
  have hbi : ∀ i, Integrable (b i) := fun i => hk_integrable r (x' i)
  have hI : ∀ i, Integrable (fun w : Fin n → ℝ => ∏ j, cmpuH a b i j (w j)) := fun i =>
    Integrable.fintype_prod fun j => cmpuH_integrable a b hai hbi i j
  calc _ ≤ ∫ w : Fin n → ℝ, ∑ i, ∏ j, cmpuH a b i j (w j) :=
        integral_mono ((cmpu_prod_integrable x).sub (cmpu_prod_integrable x')).abs
          (integrable_finsetSum _ fun i _ => hI i)
          (cmpu_tele a b (fun _ _ => hk_nonneg _ _) (fun _ _ => hk_nonneg _ _))
    _ = ∑ i, ∫ y, |a i y - b i y| := by
        rw [integral_finsetSum _ fun i _ => hI i]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_fintype_prod_volume_eq_prod]
        exact cmpuH_integral a b (fun i => hk_integral hr _) (fun i => hk_integral hr _) i
    _ ≤ _ := Finset.sum_le_sum fun i _ => hk_L1_space hr _ _

private lemma cmpu_min {r δ d : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (hd : d ≤ δ) :
    min 2 (d / Real.sqrt r) ≤ 2 * Real.sqrt δ * r ^ (-(1 / 4) : ℝ) := by
  have hs := Real.sqrt_pos.2 hr
  have h1 : r ^ (-(1 / 4) : ℝ) = 1 / Real.sqrt (Real.sqrt r) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le, Real.rpow_neg hr.le, one_div]
    norm_num
  have h2 : 2 * Real.sqrt δ * r ^ (-(1 / 4) : ℝ) = 2 * Real.sqrt (δ / Real.sqrt r) := by
    rw [h1, Real.sqrt_div hδ]; ring
  rw [h2]
  have h3 : d / Real.sqrt r ≤ δ / Real.sqrt r := by gcongr
  have h4 : 0 ≤ δ / Real.sqrt r := by positivity
  refine (min_le_min_left _ h3).trans ?_
  set c := δ / Real.sqrt r
  have h5 := Real.sq_sqrt h4
  have h6 := Real.sqrt_nonneg c
  rcases le_total 1 (Real.sqrt c) with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by nlinarith)

private lemma cmpu_L1' {n : ℕ} {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (x x' : Fin n → ℝ)
    (h : ∀ i, |x i - x' i| ≤ δ) :
    ∫ w : Fin n → ℝ, |∏ i, heatKernel r (x i - w i) - ∏ i, heatKernel r (x' i - w i)| ≤
      n * (2 * Real.sqrt δ * r ^ (-(1 / 4) : ℝ)) := by
  refine (cmpu_L1 hr x x').trans ((Finset.sum_le_sum fun i _ => cmpu_min hr hδ (h i)).trans ?_)
  simp

private lemma cmpu_PP {n : ℕ} {r δ C : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (hC0 : 0 ≤ C)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : Measurable ψ) (hC : ∀ w, |ψ w| ≤ C) (x x' : Fin n → ℝ)
    (h : ∀ i, |x i - x' i| ≤ δ) :
    |PP r ψ x - PP r ψ x'| ≤ C * (n * (2 * Real.sqrt δ)) * r ^ (-(1 / 4) : ℝ) := by
  have hK := ((cmpu_prod_integrable (r := r) x).sub (cmpu_prod_integrable (r := r) x')).abs
  unfold PP
  rw [← integral_sub (PP_integrable hr hψ hC x) (PP_integrable hr hψ hC x')]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono ((PP_integrable hr hψ hC x).sub (PP_integrable hr hψ hC x')).abs
    (hK.const_mul C) fun w => ?_).trans ?_
  · simp only [Pi.sub_apply]
    rw [← sub_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC w) (abs_nonneg _)
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (cmpu_L1' hr hδ x x' h) hC0).trans (le_of_eq (by ring))

private lemma cmpu_q {n : ℕ} {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (x' : Fin n → ℝ) (y y' : ℝ)
    (h : |y - y'| ≤ δ) (i : Fin n) :
    Integrable (fun w : Fin n → ℝ => (∏ k, heatKernel r (x' k - w k)) *
      |heatKernel r (y - w i) - heatKernel r (y' - w i)|) ∧
    ∫ w : Fin n → ℝ, (∏ k, heatKernel r (x' k - w k)) *
      |heatKernel r (y - w i) - heatKernel r (y' - w i)| ≤
        1 / Real.sqrt r * (2 * Real.sqrt δ * r ^ (-(1 / 4) : ℝ)) := by
  set c : Fin n → ℝ → ℝ := fun k z => heatKernel r (x' k - z) *
    (if i = k then |heatKernel r (y - z) - heatKernel r (y' - z)| else 1) with hc
  have he : (fun w : Fin n → ℝ => (∏ k, heatKernel r (x' k - w k)) *
      |heatKernel r (y - w i) - heatKernel r (y' - w i)|) = fun w => ∏ k, c k (w k) := by
    funext w
    simp only [hc, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, ite_true]
  have hd : Integrable (fun z => |heatKernel r (y - z) - heatKernel r (y' - z)|) :=
    ((hk_integrable r y).sub (hk_integrable r y')).abs
  have hm : AEStronglyMeasurable (fun z => heatKernel r (x' i - z)) volume :=
    (hk_integrable r (x' i)).aestronglyMeasurable
  have hbd : ∀ z, ‖heatKernel r (x' i - z)‖ ≤ 1 / Real.sqrt r := fun z => by
    rw [Real.norm_of_nonneg (hk_nonneg _ _)]; exact hk_le_one_div_sqrt hr _
  have hci : ∀ k, Integrable (c k) := fun k => by
    by_cases hk : i = k
    · subst hk
      simpa [hc] using hd.bdd_mul hm (ae_of_all _ hbd)
    · simpa [hc, hk] using hk_integrable r (x' k)
  rw [he]
  refine ⟨Integrable.fintype_prod hci, ?_⟩
  rw [integral_fintype_prod_volume_eq_prod, Finset.prod_eq_single i]
  · have h1 : ∫ z, c i z ≤ ∫ z, 1 / Real.sqrt r *
        |heatKernel r (y - z) - heatKernel r (y' - z)| := by
      refine integral_mono (hci i) (hd.const_mul _) fun z => ?_
      simp only [hc, ite_true]
      exact mul_le_mul_of_nonneg_right (hk_le_one_div_sqrt hr _) (abs_nonneg _)
    refine h1.trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((hk_L1_space hr y y').trans (cmpu_min hr hδ h))
      (by positivity)
  · intro k _ hk
    simpa [hc, hk.symm] using hk_integral hr (x' k)
  · simp

private lemma cmpu_col {n : ℕ} {r δ C : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (hC0 : 0 ≤ C)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : Measurable ψ) (hC : ∀ w, |ψ w| ≤ C) (x x' : Fin n → ℝ)
    (h : ∀ i, |x i - x' i| ≤ δ) (i j : Fin n) :
    |PP r (fun w => heatKernel r (x j - w i) * ψ w) x -
      PP r (fun w => heatKernel r (x' j - w i) * ψ w) x'| ≤
      C * ((n + 1) * (2 * Real.sqrt δ)) * r ^ (-(3 / 4) : ℝ) := by
  have hK := ((cmpu_prod_integrable (r := r) x).sub (cmpu_prod_integrable (r := r) x')).abs
  obtain ⟨hq, hq'⟩ := cmpu_q hr hδ x' (x j) (x' j) (h j) i
  have hm : ∀ y : Fin n → ℝ, Measurable fun w : Fin n → ℝ => heatKernel r (y j - w i) * ψ w :=
    fun y => ((hk_cont r).measurable.comp (by fun_prop)).mul hψ
  have hb : ∀ y w : Fin n → ℝ, |heatKernel r (y j - w i) * ψ w| ≤ 1 / Real.sqrt r * C :=
    fun y w => by
      rw [abs_mul, abs_of_nonneg (hk_nonneg _ _)]
      exact mul_le_mul (hk_le_one_div_sqrt hr _) (hC w) (abs_nonneg _) (by positivity)
  have hr4 : 1 / Real.sqrt r * r ^ (-(1 / 4) : ℝ) = r ^ (-(3 / 4) : ℝ) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
    norm_num
  have i1 := PP_integrable hr (hm x) (hb x) x
  have i2 := PP_integrable hr (hm x') (hb x') x'
  unfold PP
  rw [← integral_sub i1 i2]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono (i1.sub i2).abs
    (((hK.const_mul (1 / Real.sqrt r)).add hq).const_mul C) fun w => ?_).trans ?_
  · simp only [Pi.sub_apply, Pi.add_apply]
    set K := ∏ i, heatKernel r (x i - w i)
    set K' := ∏ i, heatKernel r (x' i - w i)
    have hK' : 0 ≤ K' := Finset.prod_nonneg fun k _ => hk_nonneg _ _
    set q := heatKernel r (x j - w i)
    set q' := heatKernel r (x' j - w i)
    have e : K * (q * ψ w) - K' * (q' * ψ w) = ψ w * (q * (K - K') + K' * (q - q')) := by ring
    rw [e, abs_mul]
    refine mul_le_mul (hC w) ((abs_add_le _ _).trans ?_) (abs_nonneg _) hC0
    rw [abs_mul, abs_mul, abs_of_nonneg hK', abs_of_nonneg (hk_nonneg _ _ : 0 ≤ q)]
    have := mul_le_mul_of_nonneg_right (hk_le_one_div_sqrt hr (x j - w i)) (abs_nonneg (K - K'))
    linarith
  · rw [integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add (hK.const_mul _) hq, integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left (cmpu_L1' hr hδ x x' h)
      (by positivity : 0 ≤ 1 / Real.sqrt r)
    rw [← hr4]
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 hq') hC0).trans (le_of_eq (by ring))

private lemma cmpu_time {t a M : ℝ} (ht : 0 ≤ t) (ha : -1 < a) {F F' : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 t) (hF' : IntervalIntegrable F' volume 0 t)
    (h : ∀ s, 0 < s → s < t → |F s - F' s| ≤ M * (t - s) ^ a) :
    |(∫ s in (0 : ℝ)..t, F s) - ∫ s in (0 : ℝ)..t, F' s| ≤ M * (t ^ (a + 1) / (a + 1)) := by
  have hi : IntervalIntegrable (fun s => (t - s) ^ a) volume 0 t := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) ha).comp_sub_left t
    simpa using this.symm
  have hv : ∫ s in (0 : ℝ)..t, (t - s) ^ a = t ^ (a + 1) / (a + 1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun s => s ^ a) t, integral_rpow (Or.inl ha)]
    simp [Real.zero_rpow (by linarith : a + 1 ≠ 0)]
  rw [← intervalIntegral.integral_sub hF hF', ← hv, ← intervalIntegral.integral_const_mul,
    ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le ht ?_ (hi.const_mul M)
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) t)] with s hs hs'
  exact h s hs'.1 (lt_of_le_of_ne hs'.2 hs)

private theorem cmp_unif {n : ℕ} {T : ℝ} (z : ℝ → (Fin n → ℝ) → ℝ) (z0 : (Fin n → ℝ) → ℝ)
    (g : ℝ → (Fin n → ℝ) → ℝ) (ψ : Fin n → Fin n → ℝ → (Fin n → ℝ) → ℝ) (C : ℝ)
    (hz0m : Measurable z0)
    (hgm : Measurable fun p : ℝ × (Fin n → ℝ) => g p.1 p.2)
    (hψm : ∀ i j, Measurable fun p : ℝ × (Fin n → ℝ) => ψ i j p.1 p.2)
    (hz0b : ∀ w, |z0 w| ≤ C) (hgb : ∀ s w, |g s w| ≤ C) (hψb : ∀ i j s w, |ψ i j s w| ≤ C)
    (eq : ∀ t x, 0 < t → t ≤ T → z t x = PP t z0 x + (∫ s in (0 : ℝ)..t, PP (t - s) (g s) x) +
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∫ s in (0 : ℝ)..t, PP (t - s)
        (fun w => heatKernel (t - s) (x j - w i) * ψ i j s w) x) (s₀ : ℝ) (hs₀ : 0 < s₀) :
    ∀ ε > 0, ∃ δ > 0, ∀ t x x', s₀ ≤ t → t ≤ T → (∀ i, |x i - x' i| ≤ δ) →
      |z t x - z t x'| ≤ ε := by
  intro ε hε
  rcases lt_or_ge T s₀ with hT | hT
  · exact ⟨1, one_pos, fun t x x' h1 h2 => absurd (h1.trans h2) (not_le.2 hT)⟩
  have hT0 : 0 < T := hs₀.trans_le hT
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hz0b 0)
  set K1 : ℝ := C * (n * 2) * s₀ ^ (-(1 / 4) : ℝ)
  set K2 : ℝ := C * (n * 2) * (T ^ (-(1 / 4) + 1 : ℝ) / (-(1 / 4) + 1))
  set K3 : ℝ := C * ((n + 1) * 2) * (T ^ (-(3 / 4) + 1 : ℝ) / (-(3 / 4) + 1))
  set K : ℝ := K1 + K2 + ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, K3
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := mul_nonneg (by positivity) (div_nonneg (by positivity) (by norm_num))
  have hK3 : 0 ≤ K3 := mul_nonneg (by positivity) (div_nonneg (by positivity) (by norm_num))
  have hK : 0 ≤ K := add_nonneg (add_nonneg hK1 hK2)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hK3)
  refine ⟨(ε / (K + 1)) ^ 2, by positivity, fun t x x' h1 h2 hx => ?_⟩
  set δ := (ε / (K + 1)) ^ 2 with hδd
  have hδ : 0 ≤ δ := by positivity
  have hsδ : Real.sqrt δ = ε / (K + 1) := Real.sqrt_sq (by positivity)
  have ht : 0 < t := hs₀.trans_le h1
  have a1 : |PP t z0 x - PP t z0 x'| ≤ K1 * Real.sqrt δ := by
    refine (cmpu_PP ht hδ hC0 hz0m hz0b x x' hx).trans ?_
    have : t ^ (-(1 / 4) : ℝ) ≤ s₀ ^ (-(1 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hs₀ h1 (by norm_num)
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq (by ring))
  have a2 : |(∫ s in (0 : ℝ)..t, PP (t - s) (g s) x) - ∫ s in (0 : ℝ)..t, PP (t - s) (g s) x'| ≤
      K2 * Real.sqrt δ := by
    refine (cmpu_time (M := C * (n * (2 * Real.sqrt δ))) (a := -(1 / 4)) ht.le (by norm_num)
      (PP_src_intble hgm hgb t ht.le x) (PP_src_intble hgm hgb t ht.le x') fun s _ hs =>
        cmpu_PP (sub_pos.2 hs) hδ hC0 (hgm.comp measurable_prodMk_left) (hgb s) x x' hx).trans ?_
    have : t ^ (-(1 / 4) + 1 : ℝ) / (-(1 / 4) + 1) ≤ T ^ (-(1 / 4) + 1 : ℝ) / (-(1 / 4) + 1) :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.le h2 (by norm_num)) (by norm_num)
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq (by ring))
  have a3 : ∀ i j, |(∫ s in (0 : ℝ)..t, PP (t - s)
        (fun w => heatKernel (t - s) (x j - w i) * ψ i j s w) x) - ∫ s in (0 : ℝ)..t, PP (t - s)
        (fun w => heatKernel (t - s) (x' j - w i) * ψ i j s w) x'| ≤ K3 * Real.sqrt δ := by
    intro i j
    refine (cmpu_time (M := C * ((n + 1) * (2 * Real.sqrt δ))) (a := -(3 / 4)) ht.le (by norm_num)
      (PP_col_intble (hψm i j) (hψb i j) t ht.le x i j)
      (PP_col_intble (hψm i j) (hψb i j) t ht.le x' i j) fun s _ hs =>
        cmpu_col (sub_pos.2 hs) hδ hC0 ((hψm i j).comp measurable_prodMk_left) (hψb i j s)
          x x' hx i j).trans ?_
    have : t ^ (-(3 / 4) + 1 : ℝ) / (-(3 / 4) + 1) ≤ T ^ (-(3 / 4) + 1 : ℝ) / (-(3 / 4) + 1) :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.le h2 (by norm_num)) (by norm_num)
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq (by ring))
  have a4 := (Finset.abs_sum_le_sum_abs (fun i : Fin n => ∑ j ∈ Finset.Ioi i,
      ((∫ s in (0 : ℝ)..t, PP (t - s)
        (fun w => heatKernel (t - s) (x j - w i) * ψ i j s w) x) - ∫ s in (0 : ℝ)..t, PP (t - s)
        (fun w => heatKernel (t - s) (x' j - w i) * ψ i j s w) x')) Finset.univ).trans
    (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => a3 i j))
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at a4
  have a5 : |z t x - z t x'| ≤ K * Real.sqrt δ := by
    rw [eq t x ht h2, eq t x' ht h2]
    simp only [K, add_mul]
    rw [abs_le] at a1 a2 a4 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a4.1, a4.2]
  refine a5.trans ?_
  rw [hsδ, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-! ### The comparison principle -/

/-- sup-norm Hölder bound of the heat kernel -/
private lemma cmpb_hk_lip {r : ℝ} (hr : 0 < r) (y a b : ℝ) :
    |heatKernel r (y - a) - heatKernel r (y - b)| ≤ 2 * |a - b| / r := by
  have h2 : 0 < r / 2 := by positivity
  have e : ∀ c, heatKernel r (y - c) =
      ∫ v, heatKernel (r / 2) (c - v) * heatKernel (r / 2) (v - y) := by
    intro c
    rw [hk_conv h2 h2, add_halves, hk_sub_comm]
  have hi : ∀ c, Integrable
      (fun v => heatKernel (r / 2) (c - v) * heatKernel (r / 2) (v - y)) := by
    intro c
    refine (hk_integrable (r / 2) c).mul_bdd (c := 1 / Real.sqrt (r / 2))
      ((hk_cont _).measurable.comp (measurable_id.sub_const y)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun v => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hk_nonneg _ _)]
    exact hk_le_one_div_sqrt h2 _
  rw [e a, e b, ← integral_sub (hi a) (hi b)]
  have hd : Integrable (fun v => |heatKernel (r / 2) (a - v) - heatKernel (r / 2) (b - v)|) :=
    ((hk_integrable (r / 2) a).sub (hk_integrable (r / 2) b)).abs
  calc _ ≤ ∫ v, |heatKernel (r / 2) (a - v) - heatKernel (r / 2) (b - v)| *
        (1 / Real.sqrt (r / 2)) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hd.mul_const _) (Eventually.of_forall fun v => ?_)
        rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (hk_nonneg _ (v - y))]
        exact mul_le_mul_of_nonneg_left (hk_le_one_div_sqrt h2 _) (abs_nonneg _)
    _ ≤ (|a - b| / Real.sqrt (r / 2)) * (1 / Real.sqrt (r / 2)) := by
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right ((hk_L1_space h2 a b).trans (min_le_right _ _))
          (by positivity)
    _ = 2 * |a - b| / r := by
        rw [div_mul_div_comm, Real.mul_self_sqrt h2.le]
        field_simp

private lemma cmpb_hk_holder {r : ℝ} (hr : 0 < r) (y a b δ : ℝ) (h : |a - b| ≤ δ) :
    |heatKernel r (y - a) - heatKernel r (y - b)| ≤ Real.sqrt (2 * δ) * r ^ (-(3 / 4) : ℝ) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h
  have h1 : |heatKernel r (y - a) - heatKernel r (y - b)| ≤ r ^ (-(1 / 2) : ℝ) := by
    have e : r ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt r := by
      rw [Real.rpow_neg hr.le, Real.sqrt_eq_rpow, one_div (r ^ _)]
    rw [e, abs_sub_le_iff]
    have := hk_le_one_div_sqrt hr (y - a)
    have := hk_le_one_div_sqrt hr (y - b)
    have := hk_nonneg r (y - a)
    have := hk_nonneg r (y - b)
    constructor <;> linarith
  have h2 : |heatKernel r (y - a) - heatKernel r (y - b)| ≤ 2 * δ * r ^ (-1 : ℝ) := by
    refine (cmpb_hk_lip hr y a b).trans ?_
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    gcongr
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have e : (Real.sqrt (2 * δ) * r ^ (-(3 / 4) : ℝ)) ^ 2 =
      r ^ (-(1 / 2) : ℝ) * (2 * δ * r ^ (-1 : ℝ)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hr.le,
      mul_left_comm, ← Real.rpow_add hr]
    norm_num
  rw [e, sq]
  exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

/-- one-dimensional estimate -/
private lemma cmpb_one {r l δ K ω : ℝ} (hr : 0 < r) (hl : 0 < l) (hδ : 0 < δ) (hω : 0 ≤ ω)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hK : ∀ c, |φ c| ≤ K) (y a : ℝ)
    (h : ∀ c, |a - c| ≤ δ → |φ a - φ c| ≤ ω) :
    |heatKernel r (y - a) * φ a - ∫ c, heatKernel r (y - c) * (heatKernel l (a - c) * φ c)| ≤
      K * Real.sqrt (2 * δ) * r ^ (-(3 / 4) : ℝ) +
        (ω + 2 * K * (l / δ ^ 2)) * r ^ (-(1 / 2) : ℝ) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK a)
  have hpow : ∀ v, heatKernel r v ≤ r ^ (-(1 / 2) : ℝ) := by
    intro v
    have e : r ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt r := by
      rw [Real.rpow_neg hr.le, Real.sqrt_eq_rpow, one_div (r ^ _)]
    exact e ▸ hk_le_one_div_sqrt hr v
  set R := r ^ (-(1 / 2) : ℝ) with hR
  have hR0 : 0 ≤ R := by positivity
  set M₁ := K * Real.sqrt (2 * δ) * r ^ (-(3 / 4) : ℝ) + ω * R with hM₁
  have hM₁0 : 0 ≤ M₁ := by positivity
  have i1 := hk_integrable l a
  have hS : MeasurableSet {c : ℝ | δ ≤ |a - c|} :=
    measurableSet_le measurable_const (measurable_const.sub measurable_id).abs
  have i2 : Integrable (fun c => heatKernel r (y - c) * (heatKernel l (a - c) * φ c)) := by
    refine (i1.mul_bdd (c := K) hφ.aestronglyMeasurable
      (Eventually.of_forall hK)).bdd_mul (c := R)
      ((hk_cont _).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hk_nonneg _ _)]
    exact hpow _
  have e0 : heatKernel r (y - a) * φ a =
      ∫ c, heatKernel l (a - c) * (heatKernel r (y - a) * φ a) := by
    rw [integral_mul_const, hk_integral hl, one_mul]
  rw [e0, ← integral_sub (i1.mul_const _) i2]
  have i3 := i1.indicator hS
  calc _ ≤ ∫ c, (heatKernel l (a - c) * M₁ +
        Set.indicator {c : ℝ | δ ≤ |a - c|} (fun c => heatKernel l (a - c)) c * (2 * K * R)) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ((i1.mul_const _).add (i3.mul_const _))
          (Eventually.of_forall fun c => ?_)
        have hk0 := hk_nonneg l (a - c)
        have hc0 := hk_nonneg r (y - c)
        have ha0 := hk_nonneg r (y - a)
        have e1 : heatKernel l (a - c) * (heatKernel r (y - a) * φ a) -
            heatKernel r (y - c) * (heatKernel l (a - c) * φ c) = heatKernel l (a - c) *
            ((heatKernel r (y - a) - heatKernel r (y - c)) * φ a +
              heatKernel r (y - c) * (φ a - φ c)) := by ring
        rw [Real.norm_eq_abs, e1, abs_mul, abs_of_nonneg hk0]
        rcases le_or_gt |a - c| δ with hc | hc
        · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ hk0)
            (mul_nonneg (indicator_nonneg (fun _ _ => hk_nonneg _ _) _) (by positivity))
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hc0]
          have h1 := mul_le_mul (cmpb_hk_holder hr y a c δ hc) (hK a) (abs_nonneg _) (by positivity)
          have h2 := mul_le_mul (hpow (y - c)) (h c hc) (abs_nonneg _) hR0
          rw [hM₁]
          linarith
        · rw [indicator_of_mem (by exact hc.le)]
          refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ hk0)
          have e2 : (heatKernel r (y - a) - heatKernel r (y - c)) * φ a +
              heatKernel r (y - c) * (φ a - φ c) =
              heatKernel r (y - a) * φ a - heatKernel r (y - c) * φ c := by ring
          rw [e2]
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg ha0]
          have h1 := mul_le_mul (hpow (y - a)) (hK a) (abs_nonneg _) hR0
          have h2 := mul_le_mul (hpow (y - c)) (hK c) (abs_nonneg _) hR0
          linarith
    _ = M₁ + (∫ c in {c : ℝ | δ ≤ |a - c|}, heatKernel l (a - c)) * (2 * K * R) := by
        rw [integral_add (i1.mul_const _) (i3.mul_const _), integral_mul_const, integral_mul_const,
          hk_integral hl, one_mul, integral_indicator hS]
    _ ≤ M₁ + (l / δ ^ 2) * (2 * K * R) := by
        gcongr
        exact hk_tail hl a δ hδ
    _ = _ := by
        rw [hM₁]
        ring

private lemma cmpb_split {m : ℕ} {r : ℝ} (hr : 0 < r) (j : Fin (m + 1)) {φ : (Fin (m + 1) → ℝ) → ℝ}
    (hφ : Measurable φ) {K : ℝ} (hK : ∀ w, |φ w| ≤ K) (x : Fin (m + 1) → ℝ) :
    PP r φ x = PP r (fun v : Fin m → ℝ => ∫ c, heatKernel r (x j - c) * φ (j.insertNth c v))
      (fun k => x (j.succAbove k)) := by
  have hF := PP_integrable hr hφ hK x
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm
  unfold PP
  rw [← mp.integral_comp' (fun w : Fin (m + 1) → ℝ => (∏ i, heatKernel r (x i - w i)) * φ w)]
  have hF' := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  rw [Measure.volume_eq_prod] at hF' ⊢
  refine (integral_prod_symm _ hF').trans ?_
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [Function.comp_apply]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  change (∏ i, heatKernel r (x i - j.insertNth (α := fun _ => ℝ) c v i)) *
    φ (j.insertNth (α := fun _ => ℝ) c v) = _
  simp only [Fin.prod_univ_succAbove _ j, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

private lemma cmpb_pair {n : ℕ} {r l δ K ω : ℝ} (hr : 0 < r) (hl : 0 < l) (hδ : 0 < δ) (hω : 0 ≤ ω)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : Measurable ψ) (hK : ∀ w, |ψ w| ≤ K) (x : Fin n → ℝ) (i j : Fin n)
    (hij : i ≠ j)
    (h : ∀ w c, |w i - c| ≤ δ →
      |ψ (Function.update w j (w i)) - ψ (Function.update w j c)| ≤ ω) :
    |PP r (fun w => heatKernel r (x j - w i) * ψ (Function.update w j (w i))) x -
      PP r (fun w => heatKernel l (w i - w j) * ψ w) x| ≤
      K * Real.sqrt (2 * δ) * r ^ (-(3 / 4) : ℝ) +
        (ω + 2 * K * (l / δ ^ 2)) * r ^ (-(1 / 2) : ℝ) := by
  rcases n with _ | m
  · exact i.elim0
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hbd : ∀ s : ℝ, 0 < s → ∀ y v, |v| ≤ K → |heatKernel s y * v| ≤ 1 / Real.sqrt s * K := by
    intro s hs y v hv
    rw [abs_mul, abs_of_nonneg (hk_nonneg _ _)]
    exact mul_le_mul (hk_le_one_div_sqrt hs _) hv (abs_nonneg _) (by positivity)
  have hup : Measurable fun w : Fin (m + 1) → ℝ => Function.update w j (w (j.succAbove k)) :=
    (measurable_update' (a := j)).comp (measurable_id.prodMk (measurable_pi_apply (j.succAbove k)))
  have mA : Measurable fun w : Fin (m + 1) → ℝ => heatKernel r (x j - w (j.succAbove k)) *
      ψ (Function.update w j (w (j.succAbove k))) :=
    ((hk_cont r).measurable.comp (measurable_const.sub (measurable_pi_apply _))).mul (hψ.comp hup)
  have mB : Measurable fun w : Fin (m + 1) → ℝ => heatKernel l (w (j.succAbove k) - w j) * ψ w :=
    ((hk_cont l).measurable.comp ((measurable_pi_apply (j.succAbove k)).sub
      (measurable_pi_apply j))).mul hψ
  have e : PP r (fun w => heatKernel r (x j - w (j.succAbove k)) *
        ψ (Function.update w j (w (j.succAbove k)))) x -
      PP r (fun w => heatKernel l (w (j.succAbove k) - w j) * ψ w) x =
      PP r (fun w => heatKernel r (x j - w (j.succAbove k)) *
        ψ (Function.update w j (w (j.succAbove k))) -
        heatKernel l (w (j.succAbove k) - w j) * ψ w) x := by
    unfold PP
    rw [← integral_sub (PP_integrable hr mA (fun w => hbd r hr _ _ (hK _)) x)
      (PP_integrable hr mB (fun w => hbd l hl _ _ (hK _)) x)]
    simp only [mul_sub]
  rw [e, cmpb_split (φ := fun w => heatKernel r (x j - w (j.succAbove k)) *
      ψ (Function.update w j (w (j.succAbove k))) -
      heatKernel l (w (j.succAbove k) - w j) * ψ w) hr j (mA.sub mB) (fun w => (abs_sub _ _).trans
    (add_le_add (hbd r hr _ _ (hK _)) (hbd l hl _ _ (hK _)))) x]
  refine PP_abs_le hr.le (by positivity) (fun v => ?_) _
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.update_insertNth, mul_sub]
  have hins : Measurable fun c : ℝ => ψ (j.insertNth (α := fun _ => ℝ) c v) := by
    refine hψ.comp (measurable_pi_iff.2 fun a => ?_)
    refine Fin.succAboveCases j ?_ (fun b => ?_) a
    · simpa using measurable_id'
    · simp
  have i2 : Integrable (fun c => heatKernel r (x j - c) *
      (heatKernel l (v k - c) * ψ (j.insertNth (α := fun _ => ℝ) c v))) :=
    (hk_integrable r (x j)).mul_bdd (c := 1 / Real.sqrt l * K)
      (((hk_cont l).measurable.comp (measurable_const.sub measurable_id)).mul
        hins).aestronglyMeasurable (Eventually.of_forall fun c => hbd l hl _ _ (hK _))
  rw [integral_sub ((hk_integrable r (x j)).mul_const _) i2, integral_mul_const, hk_integral hr,
    one_mul]
  refine cmpb_one hr hl hδ hω hins (fun c => hK _) (x j) (v k) (fun c hc => ?_)
  have := h (j.insertNth (α := fun _ => ℝ) (v k) v) c (by simpa using hc)
  simpa only [Fin.insertNth_apply_succAbove, Fin.update_insertNth] using this

private lemma cmpb_time {f : ℝ → ℝ} {t T s₀ a b c : ℝ} (ht : 0 < t) (htT : t ≤ T) (hs₀ : 0 < s₀)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ s, 0 < s → s < t → |f s| ≤ a * (t - s) ^ (-(3 / 4) : ℝ) + b * (t - s) ^ (-(1 / 2) : ℝ) +
      if s < s₀ then c * (t - s) ^ (-(1 / 2) : ℝ) else 0) :
    |∫ s in (0 : ℝ)..t, f s| ≤
      4 * a * T ^ (1 / 4 : ℝ) + 2 * b * Real.sqrt T + 2 * c * Real.sqrt s₀ := by
  have hT : 0 < T := ht.trans_le htT
  set m := min t s₀ with hm
  have hm0 : 0 < m := lt_min ht hs₀
  have hint : ∀ (p d : ℝ), -1 < p → IntervalIntegrable (fun s => (d - s) ^ p) volume 0 t := by
    intro p d hp
    have := (intervalIntegral.intervalIntegrable_rpow' (a := d) (b := d - t) hp).comp_sub_left d
    simpa using this
  have hval : ∀ (p d : ℝ), -1 < p → ∫ s in (0 : ℝ)..t, (d - s) ^ p =
      (d ^ (p + 1) - (d - t) ^ (p + 1)) / (p + 1) := by
    intro p d hp
    rw [intervalIntegral.integral_comp_sub_left (fun u => u ^ p) d, integral_rpow (Or.inl hp),
      sub_zero]
  have hneg : (m - t) ^ (1 / 2 : ℝ) = 0 := by
    rcases (min_le_left t s₀).lt_or_eq with h1 | h1
    · rw [Real.rpow_def_of_neg (by rw [hm]; linarith)]
      have : (1 / 2 : ℝ) * Real.pi = Real.pi / 2 := by ring
      rw [this, Real.cos_pi_div_two, mul_zero]
    · rw [hm, h1, sub_self, Real.zero_rpow (by norm_num)]
  have hpm : ∀ s, 0 ≤ (m - s) ^ (-(1 / 2) : ℝ) := by
    intro s
    rcases le_or_gt 0 (m - s) with h1 | h1
    · positivity
    · rw [Real.rpow_def_of_neg h1]
      have : (-(1 / 2) : ℝ) * Real.pi = -(Real.pi / 2) := by ring
      rw [this, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  have i1 := (hint (-(3 / 4)) t (by norm_num)).const_mul a
  have i2 := (hint (-(1 / 2)) t (by norm_num)).const_mul b
  have i3 := (hint (-(1 / 2)) m (by norm_num)).const_mul c
  have hne : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
  have H := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := f) ht.le (by
    filter_upwards [hne] with s hs hst
    have hst' : s < t := lt_of_le_of_ne hst.2 hs
    refine (h s hst.1 hst').trans ?_
    refine add_le_add (le_refl (a * (t - s) ^ (-(3 / 4) : ℝ) + b * (t - s) ^ (-(1 / 2) : ℝ)))
      (?_ : _ ≤ c * (m - s) ^ (-(1 / 2) : ℝ))
    split_ifs with hss
    · refine mul_le_mul_of_nonneg_left ?_ hc
      refine Real.rpow_le_rpow_of_nonpos (sub_pos.2 (lt_min hst' hss)) ?_ (by norm_num)
      exact sub_le_sub_right (min_le_left _ _) _
    · exact mul_nonneg hc (hpm s)) ((i1.add i2).add i3)
  rw [Real.norm_eq_abs] at H
  refine H.trans ?_
  rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hval _ _ (by norm_num), hval _ _ (by norm_num),
    hval _ _ (by norm_num)]
  have e1 : (-(3 / 4) + 1 : ℝ) = 1 / 4 := by norm_num
  have e2 : (-(1 / 2) + 1 : ℝ) = 1 / 2 := by norm_num
  rw [e1, e2, hneg, sub_self, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
  have h1 : t ^ (1 / 4 : ℝ) ≤ T ^ (1 / 4 : ℝ) := Real.rpow_le_rpow ht.le htT (by norm_num)
  have h2 : t ^ (1 / 2 : ℝ) ≤ Real.sqrt T := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow ht.le htT (by norm_num)
  have h3 : m ^ (1 / 2 : ℝ) ≤ Real.sqrt s₀ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow hm0.le (min_le_right _ _) (by norm_num)
  have h1' := mul_le_mul_of_nonneg_left h1 ha
  have h2' := mul_le_mul_of_nonneg_left h2 hb
  have h3' := mul_le_mul_of_nonneg_left h3 hc
  linarith

private lemma cmpb_choose {K T η : ℝ} (hK : 0 ≤ K) (hη : 0 < η) : ∃ s₀ > 0, ∃ ω > 0, ∀ δ₁ > 0,
    ∃ δ > 0, δ ≤ δ₁ ∧ ∃ l > 0, 4 * (K * Real.sqrt (2 * δ)) * T ^ (1 / 4 : ℝ) +
      2 * (ω + 2 * K * (l / δ ^ 2)) * Real.sqrt T + 2 * (2 * K) * Real.sqrt s₀ ≤ η := by
  have hS : 0 ≤ Real.sqrt T := Real.sqrt_nonneg _
  have haux : ∀ A : ℝ, 0 ≤ A → A * (η / (4 * (A + 1))) ≤ η / 4 := by
    intro A hA
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨(η / (4 * (2 * (2 * K) + 1))) ^ 2, by positivity,
    η / (4 * (2 * Real.sqrt T + 1)), by positivity, fun δ₁ hδ₁ => ?_⟩
  set A := 4 * K * |T ^ (1 / 4 : ℝ)| with hA
  have hA0 : 0 ≤ A := by positivity
  set δ := min δ₁ ((η / (4 * (A + 1))) ^ 2 / 2) with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ (by positivity)
  set D := 2 * (2 * K) * Real.sqrt T with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨δ, hδ0, min_le_left _ _, δ ^ 2 * (η / (4 * (D + 1))), by positivity, ?_⟩
  rw [mul_div_cancel_left₀ _ (by positivity : δ ^ 2 ≠ 0), Real.sqrt_sq (by positivity)]
  have h1 : Real.sqrt (2 * δ) ≤ η / (4 * (A + 1)) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := min_le_right δ₁ ((η / (4 * (A + 1))) ^ 2 / 2)
    linarith
  have h2 : 4 * (K * Real.sqrt (2 * δ)) * T ^ (1 / 4 : ℝ) ≤ A * (η / (4 * (A + 1))) := by
    calc _ ≤ 4 * (K * Real.sqrt (2 * δ)) * |T ^ (1 / 4 : ℝ)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ = A * Real.sqrt (2 * δ) := by rw [hA]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hA0
  have h3 := haux A hA0
  have h4 := haux D hD0
  have h5 := haux (2 * Real.sqrt T) (by positivity)
  have h6 := haux (2 * (2 * K)) (by positivity)
  have e : 2 * (η / (4 * (2 * Real.sqrt T + 1)) + 2 * K * (η / (4 * (D + 1)))) * Real.sqrt T =
      2 * Real.sqrt T * (η / (4 * (2 * Real.sqrt T + 1))) + D * (η / (4 * (D + 1))) := by
    rw [hD]; ring
  rw [e]
  linarith

/-- the smoothed equation -/
private lemma cmpb_smooth {n : ℕ} (z : ℝ → (Fin n → ℝ) → ℝ) (g : ℝ → (Fin n → ℝ) → ℝ)
    (h : Fin n → Fin n → ℝ → (Fin n → ℝ) → ℝ) (κ : ℝ) (hκ : 0 ≤ κ) (C : ℝ)
    (hzm : Measurable fun p : ℝ × (Fin n → ℝ) => z p.1 p.2)
    (hgm : Measurable fun p : ℝ × (Fin n → ℝ) => g p.1 p.2)
    (hhm : ∀ i j, Measurable fun p : ℝ × (Fin n → ℝ) => h i j p.1 p.2)
    (hzb : ∀ s w, |z s w| ≤ C) (hgb : ∀ s w, |g s w| ≤ C) (hhb : ∀ i j s w, |h i j s w| ≤ C)
    {l : ℝ} (hl : 0 < l) (t : ℝ) (ht : 0 < t) (x : Fin n → ℝ) :
    (∀ i j, IntervalIntegrable (fun s => PP (t - s)
      (fun w => heatKernel l (w i - w j) * (h i j s w - z s w)) x) volume 0 t) ∧
    ∫ s in (0 : ℝ)..t, PP (t - s) (fun w => (g s w + ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        heatKernel l (w i - w j) * h i j s w) - (κ + ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        heatKernel l (w i - w j)) * z s w) x =
      (∫ s in (0 : ℝ)..t, PP (t - s) (fun w => g s w - κ * z s w) x) +
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∫ s in (0 : ℝ)..t, PP (t - s)
        (fun w => heatKernel l (w i - w j) * (h i j s w - z s w)) x := by
  have hkm : ∀ i j : Fin n, Measurable fun w : Fin n → ℝ => heatKernel l (w i - w j) :=
    fun i j => (hk_cont l).measurable.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  have mF : ∀ i j, Measurable fun p : ℝ × (Fin n → ℝ) =>
      heatKernel l (p.2 i - p.2 j) * (h i j p.1 p.2 - z p.1 p.2) := fun i j =>
    ((hkm i j).comp measurable_snd).mul ((hhm i j).sub hzm)
  have bF : ∀ i j s w, |heatKernel l (w i - w j) * (h i j s w - z s w)| ≤
      1 / Real.sqrt l * (C + C) := by
    intro i j s w
    rw [abs_mul, abs_of_nonneg (hk_nonneg _ _)]
    exact mul_le_mul (hk_le_one_div_sqrt hl _)
      ((abs_sub _ _).trans (add_le_add (hhb i j s w) (hzb _ _))) (abs_nonneg _) (by positivity)
  have mG : Measurable fun p : ℝ × (Fin n → ℝ) => g p.1 p.2 - κ * z p.1 p.2 :=
    hgm.sub (hzm.const_mul κ)
  have bG : ∀ s w, |g s w - κ * z s w| ≤ C + κ * C := by
    intro s w
    refine (abs_sub _ _).trans (add_le_add (hgb s w) ?_)
    rw [abs_mul, abs_of_nonneg hκ]
    exact mul_le_mul_of_nonneg_left (hzb s w) hκ
  have iF := fun i j => PP_src_intble (mF i j) (bF i j) t ht.le x
  have iG := PP_src_intble mG bG t ht.le x
  refine ⟨iF, ?_⟩
  have e1 : ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∫ s in (0 : ℝ)..t, PP (t - s)
        (fun w => heatKernel l (w i - w j) * (h i j s w - z s w)) x =
      ∫ s in (0 : ℝ)..t, ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, PP (t - s)
        (fun w => heatKernel l (w i - w j) * (h i j s w - z s w)) x := by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      exact fun j _ => iF i j
    · intro i _
      simpa only [Finset.sum_fn] using IntervalIntegrable.sum (Finset.Ioi i) fun j _ => iF i j
  have iS : IntervalIntegrable (fun s => ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, PP (t - s)
      (fun w => heatKernel l (w i - w j) * (h i j s w - z s w)) x) volume 0 t := by
    have := IntervalIntegrable.sum (Finset.univ : Finset (Fin n)) fun i _ =>
      IntervalIntegrable.sum (Finset.Ioi i) fun j _ => iF i j
    simpa only [Finset.sum_fn] using this
  rw [e1, ← intervalIntegral.integral_add iG iS]
  have hne : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hne] with s hs hst
  rw [uIoc_of_le ht.le] at hst
  have hr : 0 < t - s := sub_pos.2 (lt_of_le_of_ne hst.2 hs)
  have jF := fun i j => PP_integrable hr ((mF i j).comp (measurable_prodMk_left (x := s)))
    (bF i j s) x
  have jG := PP_integrable hr (mG.comp (measurable_prodMk_left (x := s))) (bG s) x
  simp only [Function.comp_apply] at jF jG
  unfold PP
  have e2 : ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (∫ w : Fin n → ℝ,
        (∏ i, heatKernel (t - s) (x i - w i)) * (heatKernel l (w i - w j) * (h i j s w - z s w))) =
      ∫ w : Fin n → ℝ, ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (∏ i, heatKernel (t - s) (x i - w i)) *
        (heatKernel l (w i - w j) * (h i j s w - z s w)) := by
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum]
      exact fun j _ => jF i j
    · exact fun i _ => integrable_finsetSum _ fun j _ => jF i j
  rw [e2, ← integral_add jG (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    jF i j)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

private theorem cmp {n : ℕ} {T : ℝ} (z : ℝ → (Fin n → ℝ) → ℝ) (z0 : (Fin n → ℝ) → ℝ)
    (g : ℝ → (Fin n → ℝ) → ℝ)
    (h : Fin n → Fin n → ℝ → (Fin n → ℝ) → ℝ) (κ : ℝ) (hκ : 0 ≤ κ) (C : ℝ)
    (hzm : Measurable fun p : ℝ × (Fin n → ℝ) => z p.1 p.2) (hz0m : Measurable z0)
    (hgm : Measurable fun p : ℝ × (Fin n → ℝ) => g p.1 p.2)
    (hhm : ∀ i j, Measurable fun p : ℝ × (Fin n → ℝ) => h i j p.1 p.2)
    (hzb : ∀ s w, |z s w| ≤ C) (hz0b : ∀ w, |z0 w| ≤ C) (hgb : ∀ s w, |g s w| ≤ C)
    (hhb : ∀ i j s w, |h i j s w| ≤ C)
    (hz0 : ∀ w, 0 ≤ z0 w) (hg : ∀ s w, 0 < s → s ≤ T → 0 ≤ g s w)
    (hh : ∀ i j s w, i < j → 0 < s → s ≤ T → 0 ≤ h i j s w)
    (hhu : ∀ i j s w c, h i j s (Function.update w j c) = h i j s w)
    (eq : ∀ t x, 0 < t → t ≤ T → z t x = PP t z0 x +
      (∫ s in (0 : ℝ)..t, PP (t - s) (fun w => g s w - κ * z s w) x) +
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∫ s in (0 : ℝ)..t, PP (t - s)
        (fun w => heatKernel (t - s) (x j - w i) *
          (h i j s w - z s (Function.update w j (w i)))) x) :
    ∀ t x, 0 < t → t ≤ T → 0 ≤ z t x := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hz0b 0)
  have hup : ∀ i j, Measurable fun p : ℝ × (Fin n → ℝ) =>
      z p.1 (Function.update p.2 j (p.2 i)) := by
    intro i j
    have h1 : Measurable fun p : ℝ × (Fin n → ℝ) => Function.update p.2 j (p.2 i) :=
      (measurable_update' (a := j)).comp
        (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_snd))
    exact hzm.comp (measurable_fst.prodMk h1)
  have hun := cmp_unif (T := T) z z0 (fun s w => g s w - κ * z s w)
    (fun i j s w => h i j s w - z s (Function.update w j (w i))) (2 * C + κ * C) hz0m
    (hgm.sub (hzm.const_mul κ)) (fun i j => (hhm i j).sub (hup i j))
    (fun w => (hz0b w).trans (by nlinarith))
    (fun s w => by
      have h1 := abs_le.1 (hgb s w)
      have h2 := abs_le.1 (hzb s w)
      rw [abs_le]; constructor <;> nlinarith)
    (fun i j s w => by
      have h1 := abs_le.1 (hhb i j s w)
      have h2 := abs_le.1 (hzb s (Function.update w j (w i)))
      rw [abs_le]; constructor <;> nlinarith) eq
  suffices H : ∀ ε > 0, ∀ t x, 0 < t → t ≤ T → -(2 * ε) ≤ z t x by
    intro t x ht htT
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := H (ε / 2) (by positivity) t x ht htT
    linarith
  intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (1 : ℝ) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ by positivity
  obtain ⟨s₀, hs₀, ω, hω, hch⟩ := cmpb_choose (K := 2 * C) (T := T) (η := ε / (N + 1))
    (by positivity) (by positivity)
  obtain ⟨δ₁, hδ₁, hmod⟩ := hun s₀ hs₀ ω hω
  obtain ⟨δ, hδ, hδδ, l, hl, hest⟩ := hch δ₁ hδ₁
  set M := 1 / Real.sqrt l with hM
  have hM0 : 0 ≤ M := by positivity
  have hkM : ∀ y, heatKernel l y ≤ M := fun y => hk_le_one_div_sqrt hl y
  have hkm : ∀ i j : Fin n, Measurable fun w : Fin n → ℝ => heatKernel l (w i - w j) :=
    fun i j => (hk_cont l).measurable.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  have hNM : N * M = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, M := by
    rw [hN, Finset.sum_mul]
    simp only [Finset.sum_mul, one_mul]
  have hNMC : N * (M * C) = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, M * C := by
    rw [hN, Finset.sum_mul]
    simp only [Finset.sum_mul, one_mul]
  refine cmp_bdd z z0 (fun s w => g s w + ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
      heatKernel l (w i - w j) * h i j s w) (fun w => κ + ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
      heatKernel l (w i - w j)) (fun t x => z t x - PP t z0 x - ∫ s in (0 : ℝ)..t, PP (t - s)
      (fun w => (g s w + ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        heatKernel l (w i - w j) * h i j s w) - (κ + ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        heatKernel l (w i - w j)) * z s w) x) (C + N * (M * C)) (κ + N * M) ε hzm hz0m ?_ ?_
    (fun s w => (hzb s w).trans (le_add_of_nonneg_right (by positivity)))
    (fun w => (hz0b w).trans (le_add_of_nonneg_right (by positivity))) ?_ ?_ ?_ hz0 ?_ ?_
    (fun t x _ _ => by ring)
  · refine hgm.add (Finset.measurable_fun_sum _ fun i _ =>
      Finset.measurable_fun_sum _ fun j _ => ?_)
    exact ((hkm i j).comp measurable_snd).mul (hhm i j)
  · have h1 : Measurable fun w : Fin n → ℝ => ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        heatKernel l (w i - w j) :=
      Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => hkm i j
    exact h1.const_add κ
  · intro s w
    refine (abs_add_le _ _).trans (add_le_add (hgb s w) ?_)
    rw [hNMC]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (hk_nonneg _ _)]
    exact mul_le_mul (hkM _) (hhb i j s w) (abs_nonneg _) hM0
  · intro w
    exact add_nonneg hκ (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hk_nonneg _ _)
  · intro w
    rw [hNM]
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hkM _)
  · intro s w hs hsT
    refine add_nonneg (hg s w hs hsT) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j hj => ?_)
    exact mul_nonneg (hk_nonneg _ _) (hh i j s w (Finset.mem_Ioi.1 hj) hs hsT)
  · intro t x ht htT
    obtain ⟨hBi, hBe⟩ := cmpb_smooth z g h κ hκ C hzm hgm hhm hzb hgb hhb hl t ht x
    have key : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i,
        |(∫ s in (0 : ℝ)..t, PP (t - s) (fun w => heatKernel (t - s) (x j - w i) *
          (h i j s w - z s (Function.update w j (w i)))) x) -
        ∫ s in (0 : ℝ)..t, PP (t - s)
          (fun w => heatKernel l (w i - w j) * (h i j s w - z s w)) x| ≤ ε / (N + 1) * 1 := by
      intro i j hj
      have hij : i ≠ j := (Finset.mem_Ioi.1 hj).ne
      have hAi := PP_col_intble (φ := fun s w => h i j s w - z s (Function.update w j (w i)))
        ((hhm i j).sub (hup i j)) (C := C + C)
        (fun s w => (abs_sub _ _).trans (add_le_add (hhb i j s w) (hzb _ _))) t ht.le x i j
      rw [← intervalIntegral.integral_sub hAi (hBi i j), mul_one]
      refine (cmpb_time ht htT hs₀ (by positivity) (by positivity)
        (by positivity : 0 ≤ 2 * (2 * C)) ?_).trans hest
      intro s hs hst
      have hr : 0 < t - s := sub_pos.2 hst
      have hψm : Measurable fun w => h i j s w - z s w :=
        ((hhm i j).comp measurable_prodMk_left).sub (hzm.comp measurable_prodMk_left)
      have hψb : ∀ w, |h i j s w - z s w| ≤ 2 * C := fun w => by
        rw [two_mul]
        exact (abs_sub _ _).trans (add_le_add (hhb i j s w) (hzb _ _))
      have hpr : ∀ ω' : ℝ, 0 ≤ ω' → (∀ (w : Fin n → ℝ) (c : ℝ), |w i - c| ≤ δ →
          |z s (Function.update w j (w i)) - z s (Function.update w j c)| ≤ ω') → _ :=
        fun ω' h0 h' =>
        cmpb_pair hr hl hδ h0 hψm hψb x i j hij (fun w c hc => by
          rw [hhu, hhu, sub_sub_sub_cancel_left, abs_sub_comm]
          exact h' w c hc)
      simp only [hhu] at hpr
      split_ifs with hss
      · have := hpr (2 * C) (by positivity) (fun w c _ => by
          rw [two_mul]
          exact (abs_sub _ _).trans (add_le_add (hzb _ _) (hzb _ _)))
        refine this.trans ?_
        have : 0 ≤ ω * (t - s) ^ (-(1 / 2) : ℝ) := by positivity
        have : 0 ≤ C * (t - s) ^ (-(1 / 2) : ℝ) := by positivity
        nlinarith
      · rw [add_zero]
        refine hpr ω hω.le (fun w c hc => ?_)
        refine hmod s _ _ (not_lt.1 hss) (hst.le.trans htT) (fun k => ?_)
        rcases eq_or_ne k j with rfl | hk
        · simpa using hc.trans hδδ
        · simp [hk, hδ₁.le]
    have e1 : z t x - PP t z0 x - ∫ s in (0 : ℝ)..t, PP (t - s)
        (fun w => (g s w + ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          heatKernel l (w i - w j) * h i j s w) - (κ + ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          heatKernel l (w i - w j)) * z s w) x =
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ((∫ s in (0 : ℝ)..t, PP (t - s)
          (fun w => heatKernel (t - s) (x j - w i) *
            (h i j s w - z s (Function.update w j (w i)))) x) -
        ∫ s in (0 : ℝ)..t, PP (t - s)
          (fun w => heatKernel l (w i - w j) * (h i j s w - z s w)) x) := by
      simp only [Finset.sum_sub_distrib]
      rw [hBe]
      nth_rw 1 [eq t x ht htT]
      ring
    simp only [e1]
    calc _ ≤ ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ε / (N + 1) * 1 :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => key i j hj))
      _ = ε / (N + 1) * N := by
          rw [hN]
          simp only [Finset.mul_sum]
      _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith

/-! ### An exponential functional -/

private noncomputable def cora_m (ρ z : ℝ) : ℝ := ww ρ z / ρ * (3 / 4 - z ^ 2 / (8 * ρ))
private noncomputable def cora_k (t b : ℝ) : ℝ := 14 * √(4 * Real.pi) / √(t - b)
private noncomputable def cora_Q (t b a z : ℝ) : ℝ := cora_k t b * heatKernel (2 * t - b - a) z
private noncomputable def cora_D (d D x y : ℝ) : ℝ :=
  200 * (1 / d + 1 / d ^ 2) * Real.exp (-(x - y) ^ 2 / (8 * D))
private lemma cora_ww {ρ : ℝ} (hρ : 0 < ρ) (z : ℝ) :
    ww ρ z = 14 * √(4 * Real.pi) / √ρ * heatKernel (2 * ρ) z := by
  have h4 : (0 : ℝ) < √(4 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hs : 0 < √ρ := Real.sqrt_pos.2 hρ
  have h1 : √(2 * Real.pi * (2 * ρ)) = √(4 * Real.pi) * √ρ := by
    rw [← Real.sqrt_mul (by positivity)]; ring_nf
  have h2 : √ρ * √ρ = ρ := Real.mul_self_sqrt hρ.le
  unfold ww heatKernel
  rw [ite_eq_right (by positivity), h1, show 2 * (2 * ρ) = 4 * ρ by ring]
  field_simp
  rw [sq, h2]
private lemma cora_Q_diag {t a : ℝ} (h : a < t) (z : ℝ) : cora_Q t a a z = ww (t - a) z := by
  rw [cora_ww (sub_pos.2 h), cora_Q, cora_k, show 2 * t - a - a = 2 * (t - a) by ring]
private lemma cora_ww_nonneg {ρ : ℝ} (hρ : 0 < ρ) (z : ℝ) : 0 ≤ ww ρ z := by
  unfold ww; positivity
private lemma cora_super {ρ : ℝ} (hρ : 0 < ρ) (z : ℝ) : cora_m ρ z ≤ 1 / 4 * ww ρ z ^ 2 := by
  have key : ∀ w : ℝ, 0 ≤ w → 3 / 4 - w / 2 ≤ 7 / 2 * Real.exp (-w) := by
    intro w hw
    by_cases h : w ≤ 2
    · have h1 : (1 - w / 2) ^ 2 ≤ Real.exp (-w) := by
        rw [show -w = -(w / 2) + -(w / 2) by ring, Real.exp_add, ← sq]
        have := Real.add_one_le_exp (-(w / 2))
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [sq_nonneg (w - 12 / 7)]
    · have := Real.exp_pos (-w)
      linarith
  have hk := key (z ^ 2 / (4 * ρ)) (by positivity)
  have hw := cora_ww_nonneg hρ z
  have e : ww ρ z = 14 / ρ * Real.exp (-(z ^ 2 / (4 * ρ))) := by unfold ww; ring_nf
  have e2 : 1 / 4 * ww ρ z ^ 2 = ww ρ z / ρ * (7 / 2 * Real.exp (-(z ^ 2 / (4 * ρ)))) := by
    rw [e]; field_simp; ring
  rw [e2, cora_m]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc 3 / 4 - z ^ 2 / (8 * ρ) = 3 / 4 - z ^ 2 / (4 * ρ) / 2 := by field_simp; ring
    _ ≤ _ := hk
private lemma cora_dom {d D ρ : ℝ} (hd : 0 < d) (h1 : d ≤ ρ) (h2 : ρ ≤ D) (x y : ℝ) :
    |ww ρ (x - y)| ≤ cora_D d D x y ∧ |ww ρ (x - y) ^ 2| ≤ cora_D d D x y ∧
      |cora_m ρ (x - y)| ≤ cora_D d D x y := by
  have hρ : 0 < ρ := hd.trans_le h1
  have hD : 0 < D := hρ.trans_le h2
  set z := x - y
  set w := z ^ 2 / (4 * ρ) with hw
  have hw0 : 0 ≤ w := by positivity
  set E := Real.exp (-(w / 2)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hwE : w / 2 * E ≤ 1 := by
    have := Real.add_one_le_exp (w / 2)
    have h3 : E * Real.exp (w / 2) = 1 := by rw [hE, ← Real.exp_add]; simp
    nlinarith
  have hED : E ≤ Real.exp (-z ^ 2 / (8 * D)) := by
    refine Real.exp_le_exp.2 ?_
    have : z ^ 2 / (8 * D) ≤ z ^ 2 / (8 * ρ) := by gcongr
    have e : w / 2 = z ^ 2 / (8 * ρ) := by rw [hw]; field_simp; ring
    rw [e, neg_div]; linarith
  have e : ww ρ z = 14 * ρ⁻¹ * (E * E) := by
    rw [hE, ← Real.exp_add, ww, hw]; ring_nf
  have hi : ρ⁻¹ ≤ 1 / d := by rw [one_div]; gcongr
  have hi0 : 0 < ρ⁻¹ := by positivity
  have hi2 : ρ⁻¹ ^ 2 ≤ 1 / d ^ 2 := by
    calc ρ⁻¹ ^ 2 ≤ (1 / d) ^ 2 := by gcongr
      _ = _ := by ring
  have hd1 : 0 < 1 / d := by positivity
  have hd2 : 0 < 1 / d ^ 2 := by positivity
  have hEE : E * E ≤ E := by nlinarith
  have goal : ∀ c : ℝ, c ≤ 200 * (1 / d + 1 / d ^ 2) * E → c ≤ cora_D d D x y := fun c hc =>
    hc.trans (mul_le_mul_of_nonneg_left hED (by positivity))
  refine ⟨goal _ ?_, goal _ ?_, goal _ ?_⟩
  · rw [abs_of_nonneg (cora_ww_nonneg hρ z), e]
    calc 14 * ρ⁻¹ * (E * E) ≤ 14 * (1 / d) * E := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hE0.le
  · rw [abs_of_nonneg (sq_nonneg _), e]
    calc (14 * ρ⁻¹ * (E * E)) ^ 2 = 196 * ρ⁻¹ ^ 2 * (E * E * (E * E)) := by ring
      _ ≤ 196 * (1 / d ^ 2) * (E * 1) := by gcongr; nlinarith
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (by linarith) hE0.le
  · have e3 : cora_m ρ z = 14 * ρ⁻¹ ^ 2 * (E * (3 / 4 * E - w / 2 * E)) := by
      rw [cora_m, e, show z ^ 2 / (8 * ρ) = w / 2 by rw [hw]; field_simp; ring]; ring
    have h5 : |3 / 4 * E - w / 2 * E| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [mul_nonneg hw0 hE0.le]
    rw [e3, abs_mul, abs_mul E, abs_of_pos hE0, abs_of_pos (by positivity)]
    calc 14 * ρ⁻¹ ^ 2 * (E * |3 / 4 * E - w / 2 * E|) ≤ 14 * (1 / d ^ 2) * (E * 1) := by gcongr
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (by linarith) hE0.le
private lemma cora_D_int {d D : ℝ} (hD : 0 < D) (x : ℝ) : Integrable (cora_D d D x) := by
  have h := (integrable_exp_neg_mul_sq (b := 1 / (8 * D)) (by positivity)).comp_sub_left x
  refine (h.const_mul (200 * (1 / d + 1 / d ^ 2))).congr (Eventually.of_forall fun y => ?_)
  simp only [cora_D]; congr 2; ring
private lemma cora_taylor (C x h : ℝ) (hx : |x| ≤ C) (hh : |x + h| ≤ C) :
    |Real.exp (-(x + h)) - Real.exp (-x) - -Real.exp (-x) * h - 1 / 2 * (Real.exp (-x) * (h * h))|
      ≤ Real.exp C * Real.exp (2 * C) * |h| ^ 3 := by
  have h1 : ‖Real.exp (-h) - ∑ m ∈ Finset.range 3, (-h) ^ m / m.factorial‖ ≤
      ‖-h‖ ^ 3 * Real.exp ‖-h‖ := by
    have := Complex.norm_exp_sub_sum_le_norm_mul_exp (((-h : ℝ)) : ℂ) 3
    rw [Complex.norm_real] at this
    rw [← Complex.norm_real]
    push_cast at this ⊢
    exact this
  have hh2 : |h| ≤ 2 * C := by
    have := abs_sub (x + h) x
    rw [show x + h - x = h by ring] at this; linarith
  have e : Real.exp (-(x + h)) - Real.exp (-x) - -Real.exp (-x) * h -
      1 / 2 * (Real.exp (-x) * (h * h)) =
      Real.exp (-x) * (Real.exp (-h) - ∑ m ∈ Finset.range 3, (-h) ^ m / m.factorial) := by
    rw [neg_add, Real.exp_add]; simp [Finset.sum_range_succ, Nat.factorial]; ring
  rw [e, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
  refine mul_le_mul (Real.exp_le_exp.2 (by linarith [neg_le_abs x])) ?_ (abs_nonneg _)
    (Real.exp_pos _).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_neg] at h1
  refine h1.trans ?_
  rw [mul_comm]
  gcongr
private lemma cora_pint {Ω : Type*} [MeasurableSpace Ω] {K : ℝ → ℝ → ℝ} {H : ℝ → ℝ → Ω → ℝ}
    (hK : Measurable fun p : ℝ × ℝ => K p.1 p.2)
    (hH : Measurable fun p : (ℝ × ℝ) × Ω => H p.1.1 p.1.2 p.2) (x : ℝ) :
    Measurable fun p : ℝ × Ω => ∫ y, K p.1 (x - y) * H p.1 y p.2 := by
  have h : StronglyMeasurable fun q : (ℝ × Ω) × ℝ => K q.1.1 (x - q.2) * H q.1.1 q.2 q.1.2 := by
    refine Measurable.stronglyMeasurable (Measurable.mul ?_ ?_)
    · exact hK.comp (measurable_fst.fst.prodMk (measurable_const.sub measurable_snd))
    · exact hH.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  exact h.integral_prod_right'.measurable
private lemma cora_int {k D g : ℝ → ℝ} (hk : Measurable k) (hg : Measurable g)
    (hD : Integrable D) (hkD : ∀ y, |k y| ≤ D y) (hg1 : ∀ y, |g y| ≤ 1) :
    Integrable (fun y => k y * g y) ∧ |∫ y, k y * g y| ≤ ∫ y, D y := by
  have hb : ∀ y, ‖k y * g y‖ ≤ D y := fun y => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |k y| * |g y| ≤ |k y| * 1 := by gcongr; exact hg1 y
      _ ≤ D y := by rw [mul_one]; exact hkD y
  refine ⟨hD.mono' (hk.mul hg).aestronglyMeasurable (Eventually.of_forall hb), ?_⟩
  exact norm_integral_le_of_norm_le hD (Eventually.of_forall hb)
private lemma cora_E {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {C : ℝ} (hZ : ∀ ω, |Z ω| ≤ C) : |∫ ω, Z ω ∂P| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := P) (f := Z) (C := C)
    (Eventually.of_forall hZ)
  simpa using this
private lemma cora_bi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {C : ℝ} (hm : Measurable Z) (hZ : ∀ ω, |Z ω| ≤ C) : Integrable Z P :=
  Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hZ)
private lemma cora_swap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k D : ℝ → ℝ} {G : Ω → ℝ} {H : ℝ → Ω → ℝ} (hk : Measurable k)
    (hD : Integrable D) (hkD : ∀ y, |k y| ≤ D y) (hG : Measurable G) (hG1 : ∀ ω, |G ω| ≤ 1)
    (hH : Measurable fun p : ℝ × Ω => H p.1 p.2) (hH1 : ∀ y ω, |H y ω| ≤ 1) :
    ∫ ω, G ω * (∫ y, k y * H y ω) ∂P = ∫ y, k y * ∫ ω, G ω * H y ω ∂P := by
  have h1 : Integrable (Function.uncurry fun (ω : Ω) (y : ℝ) => G ω * (k y * H y ω))
      (P.prod volume) := by
    refine (hD.comp_snd P).mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact ((hG.comp measurable_fst).mul ((hk.comp measurable_snd).mul
        (hH.comp (measurable_snd.prodMk measurable_fst)))).aestronglyMeasurable
    · simp only [Function.uncurry, norm_mul, Real.norm_eq_abs]
      calc |G p.1| * (|k p.2| * |H p.2 p.1|) ≤ 1 * (|k p.2| * 1) := by
            gcongr
            · exact hG1 _
            · exact hH1 _ _
        _ ≤ _ := by simpa using hkD p.2
  calc ∫ ω, G ω * (∫ y, k y * H y ω) ∂P = ∫ ω, (∫ y, G ω * (k y * H y ω)) ∂P := by
        simp_rw [integral_const_mul]
    _ = ∫ y, ∫ ω, G ω * (k y * H y ω) ∂P := integral_integral_swap h1
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only; ring
private lemma cora_hkm (τ x : ℝ) : Measurable fun y => heatKernel τ (x - y) :=
  (hk_cont τ).measurable.comp (measurable_const.sub measurable_id)
private lemma cora_pm (x τ : ℝ) :
    Measurable fun y : ℝ => (x - y) ^ 2 / (2 * τ ^ 2) - 1 / (2 * τ) :=
  Continuous.measurable (by fun_prop)
private lemma cora_hk_deriv {τ₀ : ℝ} (hτ : 0 < τ₀) (x : ℝ) {g : ℝ → ℝ} (hg : Measurable g)
    (hg1 : ∀ y, |g y| ≤ 1) :
    Integrable (fun y =>
      heatKernel τ₀ (x - y) * ((x - y) ^ 2 / (2 * τ₀ ^ 2) - 1 / (2 * τ₀)) * g y) ∧
    HasDerivAt (fun τ => ∫ y, heatKernel τ (x - y) * g y)
      (∫ y, heatKernel τ₀ (x - y) * ((x - y) ^ 2 / (2 * τ₀ ^ 2) - 1 / (2 * τ₀)) * g y) τ₀ := by
  have hs : Icc (τ₀ / 2) (2 * τ₀) ∈ 𝓝 τ₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hd : ∀ z τ : ℝ, 0 < τ → HasDerivAt (fun τ => heatKernel τ z)
      (heatKernel τ z * (z ^ 2 / (2 * τ ^ 2) - 1 / (2 * τ))) τ := by
    intro z τ h
    have hπ : 0 < 2 * Real.pi * τ := by positivity
    have hq : √(2 * Real.pi * τ) ≠ 0 := (Real.sqrt_pos.2 hπ).ne'
    have e1 : HasDerivAt (fun τ : ℝ => -z ^ 2 / (2 * τ)) (z ^ 2 / (2 * τ ^ 2)) τ := by
      have := ((hasDerivAt_id τ).const_mul 2).inv (by simpa using h.ne') |>.const_mul (-z ^ 2)
      refine this.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      · simp only [id]; field_simp
      · simp [div_eq_mul_inv]
    have e2 : HasDerivAt (fun τ : ℝ => √(2 * Real.pi * τ)) (2 * Real.pi / (2 * √(2 * Real.pi * τ)))
        τ := by
      have := ((hasDerivAt_id τ).const_mul (2 * Real.pi)).sqrt hπ.ne'
      simpa using this
    have e3 := e1.exp.div e2 hq
    refine (e3.congr_deriv ?_).congr_of_eventuallyEq ?_
    · have h2 : √(2 * Real.pi * τ) ^ 2 = 2 * Real.pi * τ := Real.sq_sqrt hπ.le
      have h3 : 2 * Real.pi / (2 * √(2 * Real.pi * τ)) = √(2 * Real.pi * τ) / (2 * τ) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        linear_combination (-2) * h2
      rw [heatKernel, ite_eq_right h.ne', h3]
      field_simp
    · filter_upwards [lt_mem_nhds h] with y hy
      simp [heatKernel, hy.ne']
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun τ y => heatKernel τ (x - y) * ((x - y) ^ 2 / (2 * τ ^ 2) - 1 / (2 * τ)) * g y)
    (bound := fun y => 20 * (1 / √τ₀) * (1 / τ₀) * Real.exp (-(1 / (8 * τ₀)) * (x - y) ^ 2)) hs
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun τ => ((cora_hkm τ x).mul hg).aestronglyMeasurable
  · exact (cora_int (cora_hkm τ₀ x) hg
      (hk_integrable τ₀ x) (fun y => (abs_of_nonneg (hk_nonneg _ _)).le) hg1).1
  · exact (((cora_hkm τ₀ x).mul (cora_pm x τ₀)).mul hg).aestronglyMeasurable
  · refine Eventually.of_forall fun y τ hτ' => ?_
    have h0 : 0 < τ := by linarith [hτ'.1]
    set z := x - y
    set w := z ^ 2 / (2 * τ) with hw
    have hw0 : 0 ≤ w := by positivity
    set E := Real.exp (-(w / 2)) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hwE : w / 2 * E ≤ 1 := by
      have := Real.add_one_le_exp (w / 2)
      have h3 : E * Real.exp (w / 2) = 1 := by rw [hE, ← Real.exp_add]; simp
      nlinarith
    have hED : E ≤ Real.exp (-(1 / (8 * τ₀)) * z ^ 2) := by
      refine Real.exp_le_exp.2 ?_
      have h7 : z ^ 2 / (4 * (2 * τ₀)) ≤ z ^ 2 / (4 * τ) := by gcongr; exact hτ'.2
      have e : w / 2 = z ^ 2 / (4 * τ) := by rw [hw]; field_simp; ring
      have e' : -(1 / (8 * τ₀)) * z ^ 2 = -(z ^ 2 / (4 * (2 * τ₀))) := by field_simp; ring
      rw [e, e']; linarith
    have hq : heatKernel τ z ≤ 2 * (1 / √τ₀) * (E * E) := by
      have h8 : √τ₀ ≤ 2 * √(2 * Real.pi * τ) := by
        rw [show (2 : ℝ) * √(2 * Real.pi * τ) = √(4 * (2 * Real.pi * τ)) by
          rw [Real.sqrt_mul (by norm_num) (2 * Real.pi * τ), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]]
        refine Real.sqrt_le_sqrt ?_
        nlinarith [Real.pi_gt_three, hτ'.1, mul_pos (sub_pos.2 Real.pi_gt_three) h0]
      have h9 : 0 < √τ₀ := Real.sqrt_pos.2 hτ
      rw [heatKernel, ite_eq_right h0.ne', hE, ← Real.exp_add,
        show -(w / 2) + -(w / 2) = -z ^ 2 / (2 * τ) by rw [hw]; ring, div_eq_mul_inv, mul_comm]
      gcongr
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      calc (2 * (1 / √τ₀))⁻¹ = √τ₀ / 2 := by field_simp
        _ ≤ _ := by linarith
    have hi : 1 / τ ≤ 2 * (1 / τ₀) := by
      rw [show 2 * (1 / τ₀) = 1 / (τ₀ / 2) by field_simp]
      exact one_div_le_one_div_of_le (by linarith) hτ'.1
    have h5 : |z ^ 2 / (2 * τ ^ 2) - 1 / (2 * τ)| ≤ 1 / τ * (w + 1) := by
      rw [show z ^ 2 / (2 * τ ^ 2) - 1 / (2 * τ) = 1 / τ * (w - 1 / 2) by rw [hw]; field_simp,
        abs_mul, abs_of_pos (by positivity)]
      gcongr
      rw [abs_le]; constructor <;> linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hk_nonneg _ _)]
    have hτ0i : 0 < 1 / τ₀ := by positivity
    have h9 : 0 < 1 / √τ₀ := by have := Real.sqrt_pos.2 hτ; positivity
    calc heatKernel τ z * |z ^ 2 / (2 * τ ^ 2) - 1 / (2 * τ)| * |g y|
        ≤ 2 * (1 / √τ₀) * (E * E) * (2 * (1 / τ₀) * (w + 1)) * 1 := by
          refine mul_le_mul (mul_le_mul hq (h5.trans ?_) (abs_nonneg _) (by positivity)) (hg1 y)
            (abs_nonneg _) (by positivity)
          gcongr
      _ = 4 * (1 / √τ₀) * (1 / τ₀) * E * (2 * (w / 2 * E) + E) := by ring
      _ ≤ 4 * (1 / √τ₀) * (1 / τ₀) * E * 5 := by gcongr; linarith
      _ = 20 * (1 / √τ₀) * (1 / τ₀) * E := by ring
      _ ≤ _ := by gcongr
  · exact ((integrable_exp_neg_mul_sq (b := 1 / (8 * τ₀)) (by positivity)).comp_sub_left
      x).const_mul _
  · refine Eventually.of_forall fun y τ hτ' => ?_
    exact (hd (x - y) τ (by linarith [hτ'.1])).mul_const (g y)
private lemma cora_Em {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℝ → Ω → ℝ} (hZ : Measurable fun p : ℝ × Ω => Z p.1 p.2) :
    Measurable fun r => ∫ ω, Z r ω ∂P :=
  hZ.stronglyMeasurable.integral_prod_right'.measurable
private lemma cora_ii {f : ℝ → ℝ} (hf : Measurable f) {a b C : ℝ} (hab : a ≤ b)
    (hC : ∀ r, a ≤ r → r ≤ b → |f r| ≤ C) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := C) (by simp) hf.aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr =>
    hC r hr.1.le hr.2)
private lemma cora_one_sub {τ : ℝ} (hτ : 0 < τ) {g : ℝ → ℝ} (hg : Measurable g)
    (hg1 : ∀ y, g y ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    1 - ha τ g x = ∫ y, heatKernel τ (x - y) * (1 - g y) := by
  have h1 := (cora_int (cora_hkm τ x) hg (hk_integrable τ x)
      (fun y => (abs_of_nonneg (hk_nonneg _ _)).le)
      (fun y => abs_le.2 ⟨by linarith [(hg1 y).1], (hg1 y).2⟩)).1
  have h2 : 1 - ha τ g x = (∫ y, heatKernel τ (x - y)) - ∫ y, heatKernel τ (x - y) * g y := by
    rw [ha, ite_eq_right hτ.ne', hk_integral hτ x]
  rw [h2, ← integral_sub (hk_integrable τ x) h1]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only; ring
private lemma cora_wwm (ρ : ℝ) : Measurable (ww ρ) := by
  change Measurable fun z => ww ρ z
  unfold ww; fun_prop
private lemma cora_mm (ρ : ℝ) : Measurable (cora_m ρ) := by
  change Measurable fun z => cora_m ρ z
  unfold cora_m ww; fun_prop
private lemma cora_mtm (t : ℝ) : Measurable fun p : ℝ × ℝ => cora_m (t - p.1) p.2 := by
  unfold cora_m ww; fun_prop
private lemma cora_wtm (t : ℝ) : Measurable fun p : ℝ × ℝ => ww (t - p.1) p.2 := by
  unfold ww; fun_prop
private lemma cora_sh {k : ℝ → ℝ} (hk : Measurable k) (x : ℝ) : Measurable fun y => k (x - y) :=
  hk.comp (measurable_const.sub measurable_id)
private lemma cora_pint1 {Ω : Type*} [MeasurableSpace Ω] {k : ℝ → ℝ} {H : ℝ → Ω → ℝ}
    (hk : Measurable k) (hH : Measurable fun p : ℝ × Ω => H p.1 p.2) (x : ℝ) :
    Measurable fun ω => ∫ y, k (x - y) * H y ω := by
  have h : StronglyMeasurable fun q : Ω × ℝ => k (x - q.2) * H q.2 q.1 :=
    (((cora_sh hk x).comp measurable_snd).mul
      (hH.comp (measurable_snd.prodMk measurable_fst))).stronglyMeasurable
  exact h.integral_prod_right'.measurable
private lemma cora_g {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ} {H : ℝ → Ω → ℝ} (hG : Measurable G) (hG1 : ∀ ω, |G ω| ≤ 1)
    (hH : Measurable fun p : ℝ × Ω => H p.1 p.2) (hH1 : ∀ y ω, |H y ω| ≤ 1) :
    (Measurable fun y => ∫ ω, G ω * H y ω ∂P) ∧ ∀ y, |∫ ω, G ω * H y ω ∂P| ≤ 1 := by
  refine ⟨cora_Em ((hG.comp measurable_snd).mul hH), fun y => cora_E fun ω => ?_⟩
  rw [abs_mul]
  exact (mul_le_mul (hG1 ω) (hH1 y ω) (abs_nonneg _) zero_le_one).trans (by norm_num)
private lemma cora_sw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k D : ℝ → ℝ} {x : ℝ} {G : Ω → ℝ} {H : ℝ → Ω → ℝ} (hk : Measurable k)
    (hD : Integrable D) (hkD : ∀ y, |k (x - y)| ≤ D y) (hG : Measurable G) (hG1 : ∀ ω, |G ω| ≤ 1)
    (hH : Measurable fun p : ℝ × Ω => H p.1 p.2) (hH1 : ∀ y ω, |H y ω| ≤ 1) :
    ∫ ω, G ω * (∫ y, k (x - y) * H y ω) ∂P = ∫ y, k (x - y) * ∫ ω, G ω * H y ω ∂P ∧
      Integrable (fun ω => G ω * (∫ y, k (x - y) * H y ω)) P ∧
      |∫ ω, G ω * (∫ y, k (x - y) * H y ω) ∂P| ≤ ∫ y, D y := by
  have hb : ∀ ω, |G ω * (∫ y, k (x - y) * H y ω)| ≤ ∫ y, D y := fun ω => by
    rw [abs_mul]
    have h1 := (cora_int (cora_sh hk x) (g := fun y => H y ω) (hH.comp measurable_prodMk_right)
      hD hkD (fun y => hH1 y ω)).2
    calc _ ≤ 1 * |∫ y, k (x - y) * H y ω| := by gcongr; exact hG1 ω
      _ ≤ _ := by rwa [one_mul]
  exact ⟨cora_swap (cora_sh hk x) hD hkD hG hG1 hH hH1, cora_bi (hG.mul (cora_pint1 hk hH x)) hb,
    cora_E hb⟩
private lemma cora_k_deriv {t r : ℝ} (h : r < t) :
    HasDerivAt (cora_k t) (cora_k t r / (2 * (t - r))) r := by
  have h0 : 0 < t - r := sub_pos.2 h
  have hs : 0 < √(t - r) := Real.sqrt_pos.2 h0
  have h1 := (((hasDerivAt_id r).const_sub t).sqrt h0.ne').inv hs.ne' |>.const_mul
    (14 * √(4 * Real.pi))
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  · have h2 : √(t - r) ^ 2 = t - r := Real.sq_sqrt h0.le
    simp only [id]
    rw [h2, cora_k]
    field_simp
  · simp [cora_k, div_eq_mul_inv]
section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {u : ℝ≥0 → ℝ → Ω → ℝ} {f : ℝ → ℝ}
private lemma cora_um (h : Sol (fun _ => 0) f P F u) :
    Measurable fun p : (ℝ × ℝ) × Ω => u p.1.1.toNNReal p.1.2 p.2 :=
  (field_meas (fun t x => (h.adapted t x).mono (F.le t) le_rfl) h.cont).comp
    (((measurable_real_toNNReal.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk
      measurable_snd)
private lemma cora_uy (h : Sol (fun _ => 0) f P F u) (s : ℝ≥0) (ω : Ω) :
    Measurable fun y => u s y ω :=
  ((h.cont ω).comp (Continuous.prodMk_right s)).measurable
private lemma cora_us (h : Sol (fun _ => 0) f P F u) (s : ℝ≥0) :
    Measurable[MeasurableSpace.prod inferInstance (F s)] fun p : ℝ × Ω => u s p.1 p.2 := by
  have := @field_meas Ω (F s) (fun _ y => u s y) (fun _ y => h.adapted s y)
    (fun ω => (h.cont ω).comp (Continuous.prodMk continuous_const continuous_snd))
  exact this.comp (((@measurable_const _ _ _ (_) (0 : ℝ≥0)).prodMk measurable_fst).prodMk
    measurable_snd)
private lemma cora_v1 (h : Sol (fun _ => 0) f P F u) (s : ℝ≥0) (y : ℝ) (ω : Ω) :
    |1 - u s y ω| ≤ 1 := by
  have := h.mem s y ω
  exact abs_le.2 ⟨by linarith [this.2], by linarith [this.1]⟩
private lemma cora_uv (h : Sol (fun _ => 0) f P F u) (s : ℝ≥0) (y : ℝ) (ω : Ω) :
    |u s y ω * (1 - u s y ω)| ≤ 1 := by
  have := h.mem s y ω
  rw [abs_le]; constructor <;> nlinarith [this.1, this.2]
private lemma cora_usF (h : Sol (fun _ => 0) f P F u) (s : ℝ≥0) {k : ℝ → ℝ} (hk : Measurable k)
    (x : ℝ) : Measurable[F s] fun ω => ∫ y, k (x - y) * (1 - u s y ω) := by
  exact @cora_pint1 Ω (F s) k (fun y ω => 1 - u s y ω) hk ((cora_us h s).const_sub 1) x
private lemma cora_vm (h : Sol (fun _ => 0) f P F u) (s : ℝ≥0) :
    Measurable fun p : ℝ × Ω => 1 - u s p.1 p.2 := by
  have := (cora_um h).comp ((measurable_const (a := (s : ℝ)) |>.prodMk measurable_fst).prodMk
    (measurable_snd (α := ℝ) (β := Ω)))
  simpa [Function.comp_def] using this.const_sub 1
private lemma cora_J (h : Sol (fun _ => 0) f P F u) {a r : ℝ≥0} {T : ℝ} (har : a ≤ r)
    (hr : (r : ℝ) < T) (x : ℝ) {G : Ω → ℝ} (hG : Measurable[F a] G) (hG1 : ∀ ω, |G ω| ≤ 1) :
    ∫ y, heatKernel (T - r) (x - y) * ∫ ω, G ω * (1 - u r y ω) ∂P =
      ∫ y, heatKernel (T - a) (x - y) * ∫ ω, G ω * (1 - u a y ω) ∂P := by
  have := h.prob
  have hGm := hG.mono (F.le a) le_rfl
  have har' : (a : ℝ) ≤ r := har
  have key := h.R1 T x a r (by linarith [r.2, a.2, NNReal.coe_nonneg r]) har hr.le G hG hG1
  simp only [mul_zero, integral_zero, intervalIntegral.integral_zero] at key
  have hs : ∀ b : ℝ≥0, (b : ℝ) < T → (∫ y, heatKernel (T - b) (x - y) * ∫ ω, G ω * (1 - u b y ω) ∂P)
      = ∫ ω, G ω * (1 - ha (T - b) (fun y => u b y ω) x) ∂P ∧
      Integrable (fun ω => G ω * (1 - ha (T - b) (fun y => u b y ω) x)) P := by
    intro b hb
    have a := cora_sw (P := P) (x := x) (hk_cont (T - b)).measurable (hk_integrable (T - b) x)
      (fun y => (abs_of_nonneg (hk_nonneg _ _)).le) hGm hG1 (cora_vm h b)
      (fun y ω => cora_v1 h b y ω)
    simp_rw [← fun ω => cora_one_sub (sub_pos.2 hb) (cora_uy h b ω) (fun y => h.mem b y ω) x] at a
    exact ⟨a.1.symm, a.2.1⟩
  have ha : (a : ℝ) < T := har'.trans_lt hr
  rw [(hs r hr).1, (hs a ha).1, ← sub_eq_zero, ← integral_sub (hs r hr).2 (hs a ha).2,
    ← neg_eq_zero, ← integral_neg, ← key]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only; ring
private lemma cora_drift_der (h : Sol (fun _ => 0) f P F u) {t s₂ : ℝ} (h2 : s₂ < t) (x : ℝ)
    {s r : ℝ≥0} (hss : s ≤ r) (hs' : (r : ℝ) ≤ s₂) {G : Ω → ℝ} (hG : Measurable[F s] G)
    (hG1 : ∀ ω, |G ω| ≤ 1) :
    HasDerivAt
      (fun b => cora_k t b * ∫ y, heatKernel (2 * t - b - s) (x - y) * ∫ ω, G ω * (1 - u s y ω) ∂P)
      (∫ ω, G ω * (∫ y, cora_m (t - r) (x - y) * (1 - u r y ω)) ∂P) r := by
  have := h.prob
  have hGm := hG.mono (F.le s) le_rfl
  have hr0 : (0 : ℝ) ≤ r := r.2
  have hrt : (r : ℝ) < t := by linarith
  have hd : 0 < t - s₂ := sub_pos.2 h2
  obtain ⟨hgm, hg1⟩ := cora_g (P := P) hGm hG1 (cora_vm h r) (fun y ω => cora_v1 h r y ω)
  have hρ : 0 < 2 * t - r - r := by linarith
  obtain ⟨hi, hj⟩ := cora_hk_deriv hρ x hgm hg1
  have hin : HasDerivAt (fun b : ℝ => 2 * t - b - r) (-1) (r : ℝ) := by
    simpa using ((hasDerivAt_id (r : ℝ)).const_sub (2 * t)).sub_const (r : ℝ)
  have hj2 := HasDerivAt.comp (h := fun b : ℝ => 2 * t - b - r) (r : ℝ) hj hin
  have h3 := (cora_k_deriv hrt).mul hj2
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [(cora_sw (cora_mm (t - r)) (cora_D_int (by linarith) x)
      (fun y => (cora_dom hd (by linarith) (sub_le_self t hr0) x y).2.2) hGm hG1 (cora_vm h r)
      (fun y ω => cora_v1 h r y ω)).1]
    have hi2 := (cora_int (cora_hkm (2 * t - r - r) x) hgm (hk_integrable (2 * t - r - r) x)
      (fun y => (abs_of_nonneg (hk_nonneg _ _)).le) hg1).1
    simp only [Function.comp]
    rw [mul_neg_one, mul_neg, ← sub_eq_add_neg, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hi2.const_mul _) (hi.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [cora_m, ← cora_Q_diag hrt, cora_Q, show 2 * t - r - r = 2 * (t - r) by ring]
    have : t - (r : ℝ) ≠ 0 := (sub_pos.2 hrt).ne'
    field_simp
    ring
  · filter_upwards [gt_mem_nhds (show (r : ℝ) < 2 * t - r by linarith)] with b hb
    simp only [Pi.mul_apply, Function.comp]
    rw [cora_J h (a := s) (r := r) (T := 2 * t - b) hss (by linarith) x hG hG1]
private lemma cora_XE (h : Sol (fun _ => 0) f P F u) {t s₂ : ℝ} (h2 : s₂ < t) (x : ℝ)
    {r : ℝ≥0} (hs' : (r : ℝ) ≤ s₂) {G : Ω → ℝ} (hGm : Measurable G) (hG1 : ∀ ω, |G ω| ≤ 1) :
    (∫ ω, G ω * XX u t x r ω ∂P =
      cora_k t r * ∫ y, heatKernel (2 * t - r - r) (x - y) * ∫ ω, G ω * (1 - u r y ω) ∂P) ∧
      Integrable (fun ω => G ω * XX u t x r ω) P := by
  have := h.prob
  have hr0 : (0 : ℝ) ≤ r := r.2
  have hrt : (r : ℝ) < t := by linarith
  have hd : 0 < t - s₂ := sub_pos.2 h2
  have a := cora_sw (P := P) (cora_wwm (t - r)) (cora_D_int (by linarith) x)
      (fun y => (cora_dom hd (by linarith) (sub_le_self t hr0) x y).1) hGm hG1 (cora_vm h r)
      (fun y ω => cora_v1 h r y ω)
  unfold XX
  rw [Real.toNNReal_coe]
  refine ⟨?_, a.2.1⟩
  rw [a.1, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [← cora_Q_diag hrt, cora_Q, mul_assoc]
private lemma cora_drift (h : Sol (fun _ => 0) f P F u) {t s₂ : ℝ} (h2 : s₂ < t) (x : ℝ)
    {s s' : ℝ≥0} (hss : s ≤ s') (hs' : (s' : ℝ) ≤ s₂) {G : Ω → ℝ} (hG : Measurable[F s] G)
    (hG1 : ∀ ω, |G ω| ≤ 1) :
    ∫ ω, G ω * (XX u t x s' ω - XX u t x s ω) ∂P = ∫ r in (s : ℝ)..s', ∫ ω, G ω *
      (∫ y, cora_m (t - r) (x - y) * (1 - u r.toNNReal y ω)) ∂P := by
  have := h.prob
  have hGm := hG.mono (F.le s) le_rfl
  have hss' : (s : ℝ) ≤ s' := hss
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hd : 0 < t - s₂ := sub_pos.2 h2
  have hder : ∀ r ∈ uIcc (s : ℝ) s', HasDerivAt
      (fun b => cora_k t b * ∫ y, heatKernel (2 * t - b - s) (x - y) * ∫ ω, G ω * (1 - u s y ω) ∂P)
      (∫ ω, G ω * (∫ y, cora_m (t - r) (x - y) * (1 - u r.toNNReal y ω)) ∂P) r := by
    intro r hr
    rw [uIcc_of_le hss'] at hr
    lift r to ℝ≥0 using hs0.trans hr.1
    rw [Real.toNNReal_coe]
    exact cora_drift_der h h2 x (NNReal.coe_le_coe.1 hr.1) (hr.2.trans hs') hG hG1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder ?_]
  · have a1 := cora_XE h h2 x (hss'.trans hs') hGm hG1
    have a2 := cora_XE h h2 x hs' hGm hG1
    have a3 := cora_J h (a := s) (r := s') (T := 2 * t - s') hss (by linarith) x hG hG1
    rw [show (fun ω => G ω * (XX u t x s' ω - XX u t x s ω)) =
      fun ω => G ω * XX u t x s' ω - G ω * XX u t x s ω from funext fun ω => mul_sub _ _ _,
      integral_sub a2.2 a1.2, a2.1, a1.1, a3]
  · refine cora_ii (C := ∫ y, cora_D (t - s₂) t x y) ?_ hss' fun r h3 h4 => ?_
    · exact cora_Em (Z := fun r ω => G ω * (∫ y, cora_m (t - r) (x - y) * (1 - u r.toNNReal y ω)))
        ((hGm.comp measurable_snd).mul (cora_pint (K := fun r z => cora_m (t - r) z)
        (H := fun r y ω => 1 - u r.toNNReal y ω)
        (cora_mtm t)
        ((cora_um h).const_sub 1) x))
    · exact (cora_sw (cora_mm (t - r)) (cora_D_int (by linarith) x)
        (fun y => (cora_dom hd (by linarith) (by linarith) x y).2.2) hGm hG1 (cora_vm h _)
        (fun y ω => cora_v1 h _ y ω)).2.2
private lemma cora_kn (t b : ℝ) : 0 ≤ cora_k t b := by unfold cora_k; positivity
private lemma cora_Qd (t x : ℝ) {d : ℝ} (hd : 0 < d) : ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧
    ∀ a b : ℝ, a ≤ b → d ≤ t - b → (∀ z, |cora_Q t b a z| ≤ M) ∧
      Integrable (fun y => cora_Q t b a (x - y)) ∧
      ∫ y, |cora_Q t b a (x - y) - cora_Q t a a (x - y)| ≤ L * (b - a) := by
  set C : ℝ := 14 * √(4 * Real.pi) with hC
  have hC0 : 0 ≤ C := by positivity
  have hsd : 0 < √d := Real.sqrt_pos.2 hd
  refine ⟨C / √d * (1 / d) + C / (d * √d), C / √d * (1 / √d), by positivity, by positivity, ?_⟩
  intro a b hab hb
  have hb0 : 0 < t - b := hd.trans_le hb
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  have hτ : d ≤ 2 * t - b - a := by linarith
  have hk : cora_k t b ≤ C / √d := by
    unfold cora_k; gcongr
  have hkd : |cora_k t b - cora_k t a| ≤ C / (d * √d) * (b - a) := by
    have h1 : 0 < √(t - b) := Real.sqrt_pos.2 hb0
    have h1d : √d ≤ √(t - b) := Real.sqrt_le_sqrt hb
    have h2d : √(t - b) ≤ √(t - a) := Real.sqrt_le_sqrt (by linarith)
    have h2 : 0 < √(t - a) := h1.trans_le h2d
    have e1 : √(t - b) ^ 2 = t - b := Real.sq_sqrt hb0.le
    have e2 : √(t - a) ^ 2 = t - a := Real.sq_sqrt (by linarith)
    have e3 : √d ^ 2 = d := Real.sq_sqrt hd.le
    have e4 : cora_k t b - cora_k t a =
        C * ((b - a) / (√(t - b) * √(t - a) * (√(t - a) + √(t - b)))) := by
      rw [show b - a = √(t - a) ^ 2 - √(t - b) ^ 2 by rw [e1, e2]; ring]
      unfold cora_k
      field_simp
      ring
    rw [e4, abs_of_nonneg (by positivity)]
    calc C * ((b - a) / (√(t - b) * √(t - a) * (√(t - a) + √(t - b))))
        ≤ C * ((b - a) / (√d * √d * (√d + 0))) := by
          gcongr
          · linarith
          · linarith
      _ = C * ((b - a) / (√d ^ 2 * √d)) := by ring_nf
      _ = _ := by rw [e3]; ring
  have hI : Integrable (fun y => cora_Q t b a (x - y)) := (hk_integrable _ x).const_mul _
  refine ⟨fun z => ?_, hI, ?_⟩
  · rw [cora_Q, abs_mul, abs_of_nonneg (cora_kn t b), abs_of_nonneg (hk_nonneg _ _)]
    refine mul_le_mul hk ((hk_le_one_div_sqrt (hd.trans_le hτ) z).trans ?_) (hk_nonneg _ _)
      (by positivity)
    gcongr
  · have h3 := hk_L1_time (t := 2 * t - b - a) (t' := 2 * t - a - a) (hd.trans_le hτ)
      (by linarith) x
    have h4 := h3.trans (min_le_right _ _)
    have hi1 : Integrable fun y =>
        |heatKernel (2 * t - b - a) (x - y) - heatKernel (2 * t - a - a) (x - y)| :=
      ((hk_integrable _ x).sub (hk_integrable _ x)).abs
    have hi2 := hk_integrable (2 * t - a - a) x
    calc ∫ y, |cora_Q t b a (x - y) - cora_Q t a a (x - y)|
        ≤ ∫ y, (cora_k t b *
            |heatKernel (2 * t - b - a) (x - y) - heatKernel (2 * t - a - a) (x - y)| +
            |cora_k t b - cora_k t a| * heatKernel (2 * t - a - a) (x - y)) := by
          refine integral_mono ((hI.sub ((hk_integrable _ x).const_mul _)).abs)
            ((hi1.const_mul _).add (hi2.const_mul _)) fun y => ?_
          simp only [cora_Q]
          have e5 : ∀ p q : ℝ, cora_k t b * p - cora_k t a * q =
            cora_k t b * (p - q) + (cora_k t b - cora_k t a) * q := fun p q => by ring
          rw [e5]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (cora_kn t b), abs_of_nonneg (hk_nonneg _ (x - y))]
      _ = cora_k t b * (∫ y,
            |heatKernel (2 * t - b - a) (x - y) - heatKernel (2 * t - a - a) (x - y)|) +
            |cora_k t b - cora_k t a| * 1 := by
          rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
            integral_const_mul, hk_integral (by linarith) x]
      _ ≤ C / √d * ((b - a) / d) + C / (d * √d) * (b - a) * 1 := by
          gcongr
          refine h4.trans ?_
          rw [show 2 * t - a - a - (2 * t - b - a) = b - a by ring]
          gcongr
      _ = _ := by ring
private lemma cora_Q2 {L M δ x : ℝ} {q q' g : ℝ → ℝ} (hq : ∀ z, |q z| ≤ M) (hq' : ∀ z, |q' z| ≤ M)
    (hi : Integrable fun y => q (x - y)) (hi' : Integrable fun y => q' (x - y))
    (hL : ∫ y, |q' (x - y) - q (x - y)| ≤ L * δ) (hg : Measurable g) (hg1 : ∀ y, |g y| ≤ 1) :
    |(∫ y, q' (x - y) ^ 2 * g y) - ∫ y, q (x - y) ^ 2 * g y| ≤ 2 * M * (L * δ) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hq 0)
  have hsq : ∀ p : ℝ → ℝ, (∀ z, |p z| ≤ M) → Integrable (fun y => p (x - y)) →
      Integrable fun y => p (x - y) ^ 2 * g y := by
    intro p hp hpi
    refine (hpi.abs.const_mul M).mono' ((hpi.aestronglyMeasurable.pow 2).mul
      hg.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, sq]
    calc |p (x - y)| * |p (x - y)| * |g y| ≤ M * |p (x - y)| * 1 := by
          gcongr
          · exact hp _
          · exact hg1 y
      _ = _ := mul_one _
  rw [← integral_sub (hsq q' hq' hi') (hsq q hq hi), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (((hi'.sub hi).abs).const_mul (2 * M))
    (Eventually.of_forall fun y => ?_)).trans ?_
  · simp only [Pi.sub_apply]
    rw [Real.norm_eq_abs, show q' (x - y) ^ 2 * g y - q (x - y) ^ 2 * g y =
      (q' (x - y) + q (x - y)) * (q' (x - y) - q (x - y)) * g y by ring, abs_mul, abs_mul]
    calc _ ≤ (2 * M) * |q' (x - y) - q (x - y)| * 1 := by
          gcongr
          · exact (abs_add_le _ _).trans (by linarith [hq (x - y), hq' (x - y)])
          · exact hg1 y
      _ = _ := mul_one _
  · rw [integral_const_mul]
    simp only [Pi.sub_apply]
    gcongr
private lemma cora_pint0 {K V : ℝ → ℝ → ℝ} (hK : Measurable fun p : ℝ × ℝ => K p.1 p.2)
    (hV : Measurable fun p : ℝ × ℝ => V p.1 p.2) (x : ℝ) :
    Measurable fun r => ∫ y, K r (x - y) * V r y := by
  have h : StronglyMeasurable fun q : ℝ × ℝ => K q.1 (x - q.2) * V q.1 q.2 :=
    ((hK.comp (measurable_fst.prodMk (measurable_snd.const_sub x))).mul hV).stronglyMeasurable
  exact h.integral_prod_right'.measurable
private lemma cora_Qm (t b : ℝ) : Measurable fun p : ℝ × ℝ => cora_Q t b p.1 p.2 := by
  have h : Measurable fun p : ℝ × ℝ => heatKernel (2 * t - b - p.1) p.2 :=
    hk_meas.comp ((measurable_fst.const_sub (2 * t - b)).prodMk measurable_snd)
  exact h.const_mul (cora_k t b)
private lemma cora_hv (h : Sol (fun _ => 0) f P F u) (τ x : ℝ) (s : ℝ≥0) (ω : Ω) :
    Integrable fun y => heatKernel τ (x - y) * (1 - u s y ω) :=
  (cora_int (cora_hkm τ x) ((cora_uy h s ω).const_sub 1) (hk_integrable τ x)
    (fun _ => (abs_of_nonneg (hk_nonneg _ _)).le) (fun y => cora_v1 h s y ω)).1
private lemma cora_X1 (h : Sol (fun _ => 0) f P F u) {t : ℝ} (x : ℝ) {r : ℝ≥0} (hr : (r : ℝ) < t)
    (ω : Ω) : XX u t x r ω = cora_k t r * (1 - ha (2 * t - r - r) (fun y => u r y ω) x) := by
  rw [cora_one_sub (by linarith) (cora_uy h r ω) (fun y => h.mem r y ω) x, XX, Real.toNNReal_coe,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [← cora_Q_diag hr, cora_Q, mul_assoc]
private lemma cora_um2 (h : Sol (fun _ => 0) f P F u) :
    Measurable fun p : (ℝ × ℝ) × Ω =>
      u p.1.1.toNNReal p.1.2 p.2 * (1 - u p.1.1.toNNReal p.1.2 p.2) :=
  (cora_um h).mul ((cora_um h).const_sub 1)
private lemma cora_Nm (h : Sol (fun _ => 0) f P F u) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) (s : ℝ≥0) :
    Measurable[F s] fun ω => ha τ (fun y => u s y ω) x := by
  have e : (fun ω => ha τ (fun y => u s y ω) x) =
      fun ω => 1 - ∫ y, heatKernel τ (x - y) * (1 - u s y ω) := by
    funext ω
    rw [← cora_one_sub hτ (cora_uy h s ω) (fun y => h.mem s y ω) x]; ring
  rw [e]
  exact (cora_usF h s (hk_cont τ).measurable x).const_sub 1
private lemma cora_covA (h : Sol (fun _ => 0) f P F u) {t s₂ : ℝ} (h2 : s₂ < t) (x : ℝ) {L M : ℝ}
    (hL : 0 ≤ L) (hQ : ∀ a b : ℝ, a ≤ b → t - s₂ ≤ t - b → (∀ z, |cora_Q t b a z| ≤ M) ∧
      Integrable (fun y => cora_Q t b a (x - y)) ∧
      ∫ y, |cora_Q t b a (x - y) - cora_Q t a a (x - y)| ≤ L * (b - a))
    {s s' : ℝ≥0} (hss : s ≤ s') (hs' : (s' : ℝ) ≤ s₂) {G : Ω → ℝ} (hG : Measurable[F s] G)
    (hG1 : ∀ ω, |G ω| ≤ 1) :
    |(∫ ω, G ω * ((XX u t x s' ω - XX u t x s ω) * (XX u t x s' ω - XX u t x s ω)) ∂P) -
      ∫ r in (s : ℝ)..s', ∫ y, cora_Q t s' r (x - y) ^ 2 *
        ∫ ω, G ω * (u r.toNNReal y ω * (1 - u r.toNNReal y ω)) ∂P| ≤ (L * (s' - s)) ^ 2 := by
  have := h.prob
  have hGm := hG.mono (F.le s) le_rfl
  have hss' : (s : ℝ) ≤ s' := hss
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hs0' : (0 : ℝ) ≤ s' := s'.2
  set T : ℝ := 2 * t - s' with hT
  set k := cora_k t s' with hk
  have hTs : 0 < T - s := by linarith
  have hTs' : 0 < T - s' := by linarith
  have hB : 0 ≤ L * ((s' : ℝ) - s) := mul_nonneg hL (sub_nonneg.2 hss')
  set B := L * ((s' : ℝ) - s) with hBdef
  obtain ⟨N', hN'⟩ : ∃ N' : Ω → ℝ, ∀ ω, N' ω = ha (T - s') (fun y => u s' y ω) x :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Ω → ℝ, ∀ ω, N ω = ha (T - s) (fun y => u s y ω) x := ⟨_, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Ω → ℝ, ∀ ω, D ω =
    ∫ y, (cora_Q t s' s (x - y) - cora_Q t s s (x - y)) * (1 - u s y ω) := ⟨_, fun _ => rfl⟩
  have hNm : Measurable N := by
    rw [show N = _ from funext hN]; exact (cora_Nm h hTs x s).mono (F.le _) le_rfl
  have hNm' : Measurable N' := by
    rw [show N' = _ from funext hN']; exact (cora_Nm h hTs' x s').mono (F.le _) le_rfl
  have hDm : Measurable[F s] D := by
    rw [show D = _ from funext hD]
    exact cora_usF h s (k := fun z => cora_Q t s' s z - cora_Q t s s z)
      (((hk_cont _).measurable.const_mul _).sub ((hk_cont _).measurable.const_mul _)) x
  obtain ⟨-, hi1, hi2⟩ := hQ s s' hss' (by linarith)
  obtain ⟨-, hi0, -⟩ := hQ s s le_rfl (by linarith)
  have hDb : ∀ ω, |D ω| ≤ B := fun ω => by
    rw [hD]
    refine ((cora_int ?_ ((cora_uy h s ω).const_sub 1) (hi1.sub hi0).abs (fun y => le_rfl)
      (fun y => cora_v1 h s y ω)).2).trans hi2
    exact ((cora_hkm _ x).const_mul _).sub ((cora_hkm _ x).const_mul _)
  have hNb : ∀ ω, |N' ω - N ω| ≤ 1 := fun ω => by
    have a1 := ha_mem hTs.le (cora_uy h s ω) (fun y => h.mem s y ω) x
    have a2 := ha_mem hTs'.le (cora_uy h s' ω) (fun y => h.mem s' y ω) x
    rw [← hN] at a1; rw [← hN'] at a2
    exact abs_le.2 ⟨by linarith [a1.2, a2.1], by linarith [a1.1, a2.2]⟩
  have hX : ∀ ω, XX u t x s' ω - XX u t x s ω = -k * (N' ω - N ω) + D ω := fun ω => by
    have e1 : D ω = k * (1 - N ω) - XX u t x s ω := by
      rw [hD, hN, cora_X1 h x (by linarith) ω, cora_one_sub hTs (cora_uy h s ω)
        (fun y => h.mem s y ω) x, cora_one_sub (by linarith) (cora_uy h s ω)
        (fun y => h.mem s y ω) x, ← integral_const_mul, ← integral_const_mul,
        ← integral_sub ((cora_hv h _ x s ω).const_mul _) ((cora_hv h _ x s ω).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [cora_Q]; ring
    rw [e1, cora_X1 h x (hs'.trans_lt h2) ω, hN', hT]; ring
  have hB1 : 0 < B + 1 := by linarith
  have r1 := h.R1 T x s s' (by linarith) hss (by linarith) (fun ω => G ω * D ω / (B + 1))
    ((hG.mul hDm).div_const _) (fun ω => by
      rw [abs_div, abs_of_pos hB1, div_le_one hB1, abs_mul]
      nlinarith [hG1 ω, hDb ω, abs_nonneg (G ω), abs_nonneg (D ω)])
  have r2 := h.R2 T x x s s' (by linarith) hss (by linarith) G hG hG1
  simp only [mul_zero, integral_zero, intervalIntegral.integral_zero, sub_zero, ← hN,
    ← hN'] at r1 r2
  have hΔ : Measurable fun ω => N' ω - N ω := hNm'.sub hNm
  have hDm' := hDm.mono (F.le s) le_rfl
  have i1 : Integrable (fun ω => G ω * ((N' ω - N ω) * (N' ω - N ω))) P :=
    cora_bi (C := 1) (hGm.mul (hΔ.mul hΔ)) fun ω => by
      rw [abs_mul, abs_mul]
      calc _ ≤ (1 : ℝ) * (1 * 1) := by gcongr <;> first | exact hG1 ω | exact hNb ω
        _ = 1 := by norm_num
  have i2 : Integrable (fun ω => G ω * D ω / (B + 1) * (N' ω - N ω)) P :=
    cora_bi (C := B / (B + 1) * 1) (((hGm.mul hDm').div_const _).mul hΔ) fun ω => by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos hB1]
      calc _ ≤ 1 * B / (B + 1) * 1 := by
            gcongr <;> first | exact hG1 ω | exact hNb ω | exact hDb ω
        _ = _ := by rw [one_mul]
  have b3 : ∀ ω, |G ω * (D ω * D ω)| ≤ B ^ 2 := fun ω => by
    rw [abs_mul, abs_mul]
    calc _ ≤ 1 * (B * B) := by gcongr <;> first | exact hG1 ω | exact hDb ω
      _ = _ := by ring
  have i3 : Integrable (fun ω => G ω * (D ω * D ω)) P := cora_bi (hGm.mul (hDm'.mul hDm')) b3
  have i12 : Integrable (fun ω => k ^ 2 * (G ω * ((N' ω - N ω) * (N' ω - N ω))) +
      -2 * k * (B + 1) * (G ω * D ω / (B + 1) * (N' ω - N ω))) P :=
    (i1.const_mul _).add (i2.const_mul _)
  have e : ∫ ω, G ω * ((XX u t x s' ω - XX u t x s ω) * (XX u t x s' ω - XX u t x s ω)) ∂P =
      k ^ 2 * (∫ ω, G ω * ((N' ω - N ω) * (N' ω - N ω)) ∂P) +
      (-2 * k * (B + 1)) * (∫ ω, G ω * D ω / (B + 1) * (N' ω - N ω) ∂P) +
      ∫ ω, G ω * (D ω * D ω) ∂P := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul _) (i2.const_mul _), ← integral_add i12 i3]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [hX]
    field_simp
    ring
  have e2 : ∫ r in (s : ℝ)..s', ∫ y, cora_Q t s' r (x - y) ^ 2 *
        ∫ ω, G ω * (u r.toNNReal y ω * (1 - u r.toNNReal y ω)) ∂P =
      k ^ 2 * (∫ ω, G ω * ((N' ω - N ω) * (N' ω - N ω)) ∂P) := by
    rw [r2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [cora_Q]
    ring
  rw [e, e2, r1, mul_zero, add_zero, add_sub_cancel_left]
  exact cora_E b3
private lemma cora_cov (h : Sol (fun _ => 0) f P F u) {t s₂ : ℝ} (h2 : s₂ < t) (x : ℝ) :
    ∃ K : ℝ, ∀ (s s' : ℝ≥0), s ≤ s' → (s' : ℝ) ≤ s₂ → ∀ G : Ω → ℝ, Measurable[F s] G →
    (∀ ω, |G ω| ≤ 1) →
    |(∫ ω, G ω * ((XX u t x s' ω - XX u t x s ω) * (XX u t x s' ω - XX u t x s ω)) ∂P) -
      ∫ r in (s : ℝ)..s', ∫ ω, G ω * (∫ y, ww (t - r) (x - y) ^ 2 *
        (u r.toNNReal y ω * (1 - u r.toNNReal y ω))) ∂P| ≤
        ((s' : ℝ) - s) * (K * ((s' : ℝ) - s)) := by
  have := h.prob
  have hd : 0 < t - s₂ := sub_pos.2 h2
  obtain ⟨L, M, hL, hM, hQ⟩ := cora_Qd t x hd
  refine ⟨2 * M * L + L ^ 2, fun s s' hss hs' G hG hG1 => ?_⟩
  have hGm := hG.mono (F.le s) le_rfl
  have hss' : (s : ℝ) ≤ s' := hss
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hδ : 0 ≤ (s' : ℝ) - s := sub_nonneg.2 hss'
  have hA := cora_covA h h2 x hL hQ hss hs' hG hG1
  have hV := fun r : ℝ => cora_g (P := P)
    (H := fun y ω => u r.toNNReal y ω * (1 - u r.toNNReal y ω))
    hGm hG1 ((cora_um2 h).comp ((measurable_const (a := r) |>.prodMk measurable_fst).prodMk
      measurable_snd)) (fun y ω => cora_uv h _ y ω)
  have hsw := fun (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ s₂) => cora_sw (P := P) (x := x)
    (k := fun z => ww (t - r) z ^ 2)
    (H := fun y ω => u r.toNNReal y ω * (1 - u r.toNNReal y ω)) ((cora_wwm (t - r)).pow_const 2)
    (cora_D_int (d := t - s₂) (D := t) (by linarith) x)
    (fun y => (cora_dom hd (by linarith) (by linarith) x y).2.1) hGm hG1
    ((cora_um2 h).comp ((measurable_const (a := r) |>.prodMk measurable_fst).prodMk
      measurable_snd)) (fun y ω => cora_uv h _ y ω)
  have hdiff : ∀ r, (s : ℝ) ≤ r → r ≤ s' → |(∫ y, cora_Q t s' r (x - y) ^ 2 *
        ∫ ω, G ω * (u r.toNNReal y ω * (1 - u r.toNNReal y ω)) ∂P) -
        ∫ ω, G ω * (∫ y, ww (t - r) (x - y) ^ 2 *
          (u r.toNNReal y ω * (1 - u r.toNNReal y ω))) ∂P| ≤ 2 * M * (L * ((s' : ℝ) - s)) := by
    intro r hr1 hr2
    obtain ⟨q1, q2, q3⟩ := hQ r s' hr2 (by linarith)
    obtain ⟨p1, p2, -⟩ := hQ r r le_rfl (by linarith)
    rw [(hsw r (by linarith) (by linarith)).1]
    simp_rw [← cora_Q_diag (show r < t by linarith)]
    refine cora_Q2 p1 q1 p2 q2 (q3.trans ?_) (hV r).1 (hV r).2
    gcongr
  have m2 : Measurable fun r => ∫ ω, G ω * (∫ y, ww (t - r) (x - y) ^ 2 *
      (u r.toNNReal y ω * (1 - u r.toNNReal y ω))) ∂P :=
    cora_Em (Z := fun r ω => G ω * (∫ y, ww (t - r) (x - y) ^ 2 *
      (u r.toNNReal y ω * (1 - u r.toNNReal y ω)))) ((hGm.comp measurable_snd).mul
      (cora_pint (K := fun r z => ww (t - r) z ^ 2)
        (H := fun r y ω => u r.toNNReal y ω * (1 - u r.toNNReal y ω))
        ((cora_wtm t).pow_const 2) (cora_um2 h) x))
  have m1 : Measurable fun r => ∫ y, cora_Q t s' r (x - y) ^ 2 *
        ∫ ω, G ω * (u r.toNNReal y ω * (1 - u r.toNNReal y ω)) ∂P := by
    have hVm : Measurable fun p : ℝ × ℝ => ∫ ω, G ω * (u p.1.toNNReal p.2 ω *
        (1 - u p.1.toNNReal p.2 ω)) ∂P :=
      ((hGm.comp measurable_snd).mul (cora_um2
        h)).stronglyMeasurable.integral_prod_right'.measurable
    exact cora_pint0 (K := fun r z => cora_Q t s' r z ^ 2) ((cora_Qm t s').pow_const 2) hVm x
  have b2 := fun (r : ℝ) (hr1 : (s : ℝ) ≤ r) (hr2 : r ≤ s') =>
    (hsw r (by linarith) (by linarith)).2.2
  have I2 := cora_ii m2 hss' b2
  have I1 := cora_ii (C := 2 * M * (L * ((s' : ℝ) - s)) + ∫ y, cora_D (t - s₂) t x y) m1 hss'
    fun r hr1 hr2 => by
      have a := hdiff r hr1 hr2
      have b := b2 r hr1 hr2
      rw [abs_le] at a b ⊢
      constructor <;> linarith [a.1, a.2, b.1, b.2]
  have hS : ‖∫ r in (s : ℝ)..s', ((∫ y, cora_Q t s' r (x - y) ^ 2 *
        ∫ ω, G ω * (u r.toNNReal y ω * (1 - u r.toNNReal y ω)) ∂P) -
        ∫ ω, G ω * (∫ y, ww (t - r) (x - y) ^ 2 *
          (u r.toNNReal y ω * (1 - u r.toNNReal y ω))) ∂P)‖ ≤
      2 * M * (L * ((s' : ℝ) - s)) * |(s' : ℝ) - s| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => by
      rw [uIoc_of_le hss'] at hr
      exact hdiff r hr.1.le hr.2
  rw [intervalIntegral.integral_sub I1 I2, abs_of_nonneg hδ, Real.norm_eq_abs] at hS
  refine (abs_sub_le _ _ _).trans ((add_le_add hA hS).trans (le_of_eq ?_))
  ring
/-- the indicator of `u < 1/2` -/
private noncomputable def cora_i (u : ℝ≥0 → ℝ → Ω → ℝ) (r y : ℝ) (ω : Ω) : ℝ :=
  Set.indicator (Iio (1 / 2 : ℝ)) (fun _ => 1) (u r.toNNReal y ω)
omit mΩ in
private lemma cora_i1 (r y : ℝ) (ω : Ω) : |cora_i u r y ω| ≤ 1 := by
  unfold cora_i; rw [indicator_apply]; split_ifs <;> simp
private lemma cora_im (h : Sol (fun _ => 0) f P F u) :
    Measurable fun p : (ℝ × ℝ) × Ω => cora_i u p.1.1 p.1.2 p.2 :=
  (measurable_const.indicator measurableSet_Iio).comp (cora_um h)
private lemma cora_pt (h : Sol (fun _ => 0) f P F u) {t s₂ : ℝ} (h2 : s₂ < t) (x : ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ s₂) (ω : Ω) :
    (∫ y, cora_m (t - r) (x - y) * (1 - u r.toNNReal y ω)) -
      1 / 2 * (∫ y, ww (t - r) (x - y) ^ 2 * (u r.toNNReal y ω * (1 - u r.toNNReal y ω))) ≤
      1 / 2 * ∫ y, ww (t - r) (x - y) ^ 2 * cora_i u r y ω := by
  have hd : 0 < t - s₂ := sub_pos.2 h2
  have hρ : 0 < t - r := by linarith
  have hD := cora_D_int (d := t - s₂) (D := t) (by linarith) x
  have hdom := fun y =>
    cora_dom hd (show t - s₂ ≤ t - r by linarith) (show t - r ≤ t by linarith) x y
  have hu := cora_uy h r.toNNReal ω
  have i1 := (cora_int (cora_sh (cora_mm (t - r)) x) (hu.const_sub 1) hD (fun y => (hdom y).2.2)
    (fun y => cora_v1 h _ y ω)).1
  have i2 := (cora_int (g := fun y => u r.toNNReal y ω * (1 - u r.toNNReal y ω))
    ((cora_sh (cora_wwm (t - r)) x).pow_const 2) (hu.mul (hu.const_sub 1)) hD
    (fun y => (hdom y).2.1) (fun y => cora_uv h _ y ω)).1
  have i3 := (cora_int (g := fun y => cora_i u r y ω) ((cora_sh (cora_wwm (t - r)) x).pow_const 2)
    ((measurable_const.indicator measurableSet_Iio).comp hu) hD
    (fun y => (hdom y).2.1) (fun y => cora_i1 r y ω)).1
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
  refine integral_mono (i1.sub (i2.const_mul _)) (i3.const_mul _) fun y => ?_
  simp only
  have hs := cora_super hρ (x - y)
  have hm := h.mem r.toNNReal y ω
  set v := u r.toNNReal y ω
  have hw : 0 ≤ ww (t - r) (x - y) ^ 2 := sq_nonneg _
  have h5 : cora_m (t - r) (x - y) * (1 - v) ≤ 1 / 4 * ww (t - r) (x - y) ^ 2 * (1 - v) :=
    mul_le_mul_of_nonneg_right hs (by linarith [hm.2])
  have h6 : 1 / 4 * (1 - v) - 1 / 2 * (v * (1 - v)) ≤ 1 / 2 * cora_i u r y ω := by
    unfold cora_i
    change _ ≤ 1 / 2 * Set.indicator (Iio (1 / 2 : ℝ)) (fun _ => 1) v
    by_cases hv : v < 1 / 2
    · rw [indicator_of_mem (by exact hv)]
      nlinarith [hm.1, hm.2]
    · rw [indicator_of_notMem (by exact hv)]
      nlinarith [hm.1, hm.2, mul_nonneg (sub_nonneg.2 hm.2) (sub_nonneg.2 (not_lt.1 hv))]
  nlinarith [mul_le_mul_of_nonneg_left h6 hw]
private lemma cora_Xf (h : Sol (fun _ => 0) f P F u) {t s₂ : ℝ} (h2 : s₂ < t) (x : ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ s₂) (ω : Ω) :
    0 ≤ XX u t x r ω ∧ XX u t x r ω ≤ ∫ y, cora_D (t - s₂) t x y := by
  have hd : 0 < t - s₂ := sub_pos.2 h2
  constructor
  · refine integral_nonneg fun y => mul_nonneg (cora_ww_nonneg (by linarith) _) ?_
    linarith [(h.mem r.toNNReal y ω).2]
  · exact (le_abs_self _).trans (cora_int (cora_sh (cora_wwm (t - r)) x)
      ((cora_uy h _ ω).const_sub 1) (cora_D_int (by linarith) x)
      (fun y => (cora_dom hd (by linarith) (by linarith) x y).1) (fun y => cora_v1 h _ y ω)).2
private lemma cora_Xc (h : Sol (fun _ => 0) f P F u) {t : ℝ} (x : ℝ) {s₂ : ℝ≥0}
    (h2 : (s₂ : ℝ) < t) (s₁ : ℝ≥0) (ω : Ω) :
    ContinuousOn (fun s : ℝ≥0 => XX u t x s ω) (Icc s₁ s₂) := by
  have hd : 0 < t - s₂ := sub_pos.2 h2
  have hs2 : (0 : ℝ) ≤ s₂ := s₂.2
  have hle : ∀ s ∈ Icc s₁ s₂, (s : ℝ) ≤ s₂ := fun s hs => NNReal.coe_le_coe.2 hs.2
  unfold XX
  simp only [Real.toNNReal_coe]
  refine continuousOn_of_dominated (bound := cora_D (t - s₂) t x) (fun s _ => ?_) (fun s hs => ?_)
    (cora_D_int (by linarith) x) (Eventually.of_forall fun y => ?_)
  · exact ((cora_sh (cora_wwm (t - s)) x).mul ((cora_uy h s ω).const_sub 1)).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    have h1 := (cora_dom hd (show t - s₂ ≤ t - s by linarith [hle s hs])
      (sub_le_self t s.2) x y).1
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ |ww (t - s) (x - y)| * 1 := by gcongr; exact cora_v1 h s y ω
      _ ≤ _ := by rwa [mul_one]
  · have hu : Continuous fun s : ℝ≥0 => u s y ω :=
      (h.cont ω).comp (continuous_id.prodMk continuous_const)
    have hc : ContinuousOn (fun s : ℝ≥0 => t - (s : ℝ)) (Icc s₁ s₂) := by fun_prop
    have h0 : ∀ s ∈ Icc s₁ s₂, t - (s : ℝ) ≠ 0 := fun s hs => by linarith [hle s hs]
    have hw : ContinuousOn (fun s : ℝ≥0 => 14 / (t - (s : ℝ)) *
        Real.exp (-(x - y) ^ 2 / (4 * (t - (s : ℝ))))) (Icc s₁ s₂) :=
      (continuousOn_const.div hc h0).mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.div (continuousOn_const.mul hc) fun s hs => mul_ne_zero four_ne_zero
        (h0 s hs)))
    exact hw.mul (continuous_const.sub hu).continuousOn
private lemma cora_JE (h : Sol (fun _ => 0) f P F u) {t s₂ : ℝ} (h2 : s₂ < t)
    (x : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ s₂) :
    ∫ y, ww (t - r) (x - y) ^ 2 * ∫ ω, Set.indicator {ω | u r.toNNReal y ω < 1 / 2}
          (fun ω => Real.exp (-XX u t x r ω)) ω ∂P =
      ∫ ω, Real.exp (-XX u t x r ω) * (∫ y, ww (t - r) (x - y) ^ 2 * cora_i u r y ω) ∂P := by
  have := h.prob
  have hd : 0 < t - s₂ := sub_pos.2 h2
  obtain ⟨G, hG⟩ : ∃ G : Ω → ℝ, ∀ ω, G ω = Real.exp (-XX u t x r ω) := ⟨_, fun _ => rfl⟩
  have hGm : Measurable G := by
    rw [show G = _ from funext hG]
    have h3 := (cora_usF h r.toNNReal (cora_wwm (t - r)) x).mono (F.le _) le_rfl
    exact h3.neg.exp
  have hG1 : ∀ ω, |G ω| ≤ 1 := fun ω => by
    rw [hG, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by linarith [(cora_Xf h h2 x hr0 hr ω).1])
  have him : Measurable fun p : ℝ × Ω => cora_i u r p.1 p.2 :=
    (cora_im h).comp ((measurable_const (a := r) |>.prodMk measurable_fst).prodMk measurable_snd)
  have a := (cora_sw (P := P) (x := x) (k := fun z => ww (t - r) z ^ 2)
      (G := G) (H := fun y ω => cora_i u r y ω)
      ((cora_wwm (t - r)).pow_const 2) (cora_D_int (d := t - s₂) (D := t) (by linarith) x)
      (fun y => (cora_dom hd (by linarith) (by linarith) x y).2.1)
      hGm hG1 him (fun y ω => cora_i1 r y ω)).1
  simp only [← hG]
  refine Eq.trans ?_ a.symm
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  refine congrArg (ww (t - r) (x - y) ^ 2 * ·) ?_
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [cora_i, indicator_apply, mem_ofPred_eq, mem_Iio, mul_ite, mul_one, mul_zero]
end
private theorem cora {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {u : ℝ≥0 → ℝ → Ω → ℝ} {f : ℝ → ℝ} (h : Sol (fun _ => 0) f P F u) (t x s₁ s₂ : ℝ) (h0 : 0 ≤ s₁)
    (h12 : s₁ ≤ s₂) (h2 : s₂ < t) :
    (∫ ω, Real.exp (-XX u t x s₁ ω) ∂P) - ∫ ω, Real.exp (-XX u t x s₂ ω) ∂P ≤
      (1 / 2) * ∫ r in s₁..s₂, ∫ y, ww (t - r) (x - y) ^ 2 *
        ∫ ω, Set.indicator {ω | u r.toNNReal y ω < 1 / 2}
          (fun ω => Real.exp (-XX u t x r ω)) ω ∂P := by
  have := h.prob
  lift s₂ to ℝ≥0 using h0.trans h12
  lift s₁ to ℝ≥0 using h0
  have hab : s₁ ≤ s₂ := h12
  have hs1 : (0 : ℝ) ≤ s₁ := s₁.2
  have hd : 0 < t - s₂ := sub_pos.2 h2
  have hDi := cora_D_int (d := t - s₂) (D := t) (by linarith) x
  obtain ⟨K, hK⟩ := cora_cov h h2 x
  set C := ∫ y, cora_D (t - s₂) t x y with hC
  have hdom := fun (r : ℝ) (h3 : (s₁ : ℝ) ≤ r) (h4 : r ≤ s₂) (y : ℝ) =>
    cora_dom hd (show t - s₂ ≤ t - r by linarith) (show t - r ≤ t by linarith) x y
  set A : ℝ → Ω → ℝ := fun r ω => ∫ y, cora_m (t - r) (x - y) * (1 - u r.toNNReal y ω) with hA
  set Γ : ℝ → Ω → ℝ := fun r ω => ∫ y, ww (t - r) (x - y) ^ 2 *
    (u r.toNNReal y ω * (1 - u r.toNNReal y ω)) with hΓ
  set J : ℝ → Ω → ℝ := fun r ω => ∫ y, ww (t - r) (x - y) ^ 2 * cora_i u r y ω with hJ
  have hAm : Measurable fun p : ℝ × Ω => A p.1 p.2 :=
    cora_pint (K := fun r z => cora_m (t - r) z) (H := fun r y ω => 1 - u r.toNNReal y ω)
      (cora_mtm t) ((cora_um h).const_sub 1) x
  have hΓm : Measurable fun p : ℝ × Ω => Γ p.1 p.2 :=
    cora_pint (K := fun r z => ww (t - r) z ^ 2)
      (H := fun r y ω => u r.toNNReal y ω * (1 - u r.toNNReal y ω))
      ((cora_wtm t).pow_const 2) (cora_um2 h) x
  have hJm : Measurable fun p : ℝ × Ω => J p.1 p.2 :=
    cora_pint (K := fun r z => ww (t - r) z ^ 2) (H := fun r y ω => cora_i u r y ω)
      ((cora_wtm t).pow_const 2) (cora_im h) x
  have hXm : Measurable fun p : ℝ × Ω => XX u t x p.1 p.2 :=
    cora_pint (K := fun r z => ww (t - r) z) (H := fun r y ω => 1 - u r.toNNReal y ω)
      (cora_wtm t) ((cora_um h).const_sub 1) x
  have hAb : ∀ r ω, (s₁ : ℝ) ≤ r → r ≤ s₂ → |A r ω| ≤ C := fun r ω h3 h4 =>
    (cora_int (cora_sh (cora_mm (t - r)) x) ((cora_uy h _ ω).const_sub 1) hDi
      (fun y => (hdom r h3 h4 y).2.2) (fun y => cora_v1 h _ y ω)).2
  have hΓb : ∀ r ω, (s₁ : ℝ) ≤ r → r ≤ s₂ → |Γ r ω| ≤ C := fun r ω h3 h4 =>
    (cora_int (g := fun y => u r.toNNReal y ω * (1 - u r.toNNReal y ω))
      ((cora_sh (cora_wwm (t - r)) x).pow_const 2)
      ((cora_uy h _ ω).mul ((cora_uy h _ ω).const_sub 1)) hDi
      (fun y => (hdom r h3 h4 y).2.1) (fun y => cora_uv h _ y ω)).2
  have hJb : ∀ r ω, (s₁ : ℝ) ≤ r → r ≤ s₂ → |J r ω| ≤ C := fun r ω h3 h4 =>
    (cora_int (g := fun y => cora_i u r y ω) ((cora_sh (cora_wwm (t - r)) x).pow_const 2)
      ((measurable_const.indicator measurableSet_Iio).comp (cora_uy h _ ω)) hDi
      (fun y => (hdom r h3 h4 y).2.1) (fun y => cora_i1 r y ω)).2
  have hXb : ∀ r ω, (s₁ : ℝ) ≤ r → r ≤ s₂ → 0 ≤ XX u t x r ω ∧ XX u t x r ω ≤ C :=
    fun r ω h3 h4 => cora_Xf h h2 x (hs1.trans h3) h4 ω
  have hC0 : 0 ≤ C := integral_nonneg fun y => by unfold cora_D; positivity
  have hE1 : ∀ r ω, (s₁ : ℝ) ≤ r → r ≤ s₂ → |Real.exp (-XX u t x r ω)| ≤ 1 := fun r ω h3 h4 => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by linarith [(hXb r ω h3 h4).1])
  have hρ : Tendsto (fun δ : ℝ => K * δ) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun δ : ℝ => K * δ) (𝓝 0) (𝓝 (K * 0)) := (continuous_const_mul K).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hI := ito (P := P) (F := F) (n := 1) (fun s _ ω => XX u t x s ω) s₁ s₂ hab C
    (fun s _ _ _ => by
      have := cora_usF h s (cora_wwm (t - s)) x
      unfold XX
      simpa only [Real.toNNReal_coe] using this)
    (fun s _ ω h3 h4 => abs_le.2 ⟨by linarith [(hXb s ω h3 h4).1], (hXb s ω h3 h4).2⟩)
    (fun _ ω => cora_Xc h x h2 s₁ ω) (fun r _ ω => A r ω) (fun r _ _ ω => Γ r ω) (fun _ => hAm)
    (fun _ _ => hΓm) (fun r _ ω h3 h4 => hAb r ω h3 h4) (fun r _ _ ω h3 h4 => hΓb r ω h3 h4)
    (fun δ => K * δ) hρ
    (fun s s' _ h3 h4 h5 G hG hG1 => by
      rw [cora_drift h h2 x h4 h5 hG hG1, sub_self, abs_zero]
      have a := hK s s' h4 h5 G hG hG1
      exact (abs_nonneg _).trans a)
    (fun s s' _ _ h3 h4 h5 G hG hG1 => hK s s' h4 h5 G hG hG1)
    (fun z => Real.exp (-z 0)) (fun _ z => -Real.exp (-z 0)) (fun _ _ z => Real.exp (-z 0))
    (by fun_prop) (fun _ => by fun_prop) (fun _ _ => by fun_prop) (Real.exp C * Real.exp (2 * C))
    (fun y k hy hk => by
      simpa using cora_taylor C (y 0) (k 0) (hy 0) (hk 0))
    (fun _ => 1) measurable_const (fun _ => by simp)
  simp only [one_mul, Finset.univ_unique, Finset.sum_singleton] at hI
  have hEm : Measurable fun p : ℝ × Ω => Real.exp (-XX u t x p.1 p.2) := hXm.neg.exp
  have eJ : ∫ r in (s₁ : ℝ)..s₂, ∫ y, ww (t - r) (x - y) ^ 2 *
        ∫ ω, Set.indicator {ω | u r.toNNReal y ω < 1 / 2}
          (fun ω => Real.exp (-XX u t x r ω)) ω ∂P =
      ∫ r in (s₁ : ℝ)..s₂, ∫ ω, Real.exp (-XX u t x r ω) * J r ω ∂P := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le h12] at hr
    exact cora_JE h h2 x (hs1.trans hr.1) hr.2
  rw [eJ, ← neg_sub, hI, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  have hZm : Measurable fun p : ℝ × Ω => -Real.exp (-XX u t x p.1 p.2) * A p.1 p.2 +
      1 / 2 * (Real.exp (-XX u t x p.1 p.2) * Γ p.1 p.2) :=
    (hEm.neg.mul hAm).add ((hEm.mul hΓm).const_mul _)
  have hZb : ∀ r ω, (s₁ : ℝ) ≤ r → r ≤ s₂ → |-Real.exp (-XX u t x r ω) * A r ω +
      1 / 2 * (Real.exp (-XX u t x r ω) * Γ r ω)| ≤ 1 * C + 1 / 2 * (1 * C) := fun r ω h3 h4 => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    gcongr <;> first | exact hE1 r ω h3 h4 | exact hAb r ω h3 h4 | exact hΓb r ω h3 h4
  have hYm : Measurable fun p : ℝ × Ω => Real.exp (-XX u t x p.1 p.2) * J p.1 p.2 := hEm.mul hJm
  have hYb : ∀ r ω, (s₁ : ℝ) ≤ r → r ≤ s₂ → |Real.exp (-XX u t x r ω) * J r ω| ≤ 1 * C :=
    fun r ω h3 h4 => by
      rw [abs_mul]
      gcongr <;> first | exact hE1 r ω h3 h4 | exact hJb r ω h3 h4
  have I1 := cora_ii (cora_Em (P := P) hZm) h12 (fun r h3 h4 => cora_E fun ω => hZb r ω h3 h4)
  have I2 := cora_ii (cora_Em (P := P) hYm) h12 (fun r h3 h4 => cora_E fun ω => hYb r ω h3 h4)
  have I1' : IntervalIntegrable (fun r : ℝ => -∫ ω, (-Real.exp (-XX u t x r.toNNReal ω) * A r ω +
      1 / 2 * (Real.exp (-XX u t x r.toNNReal ω) * Γ r ω)) ∂P) volume s₁ s₂ := by
    refine I1.neg.congr fun r hr => ?_
    rw [uIoc_of_le h12] at hr
    simp only [Pi.neg_apply]
    rw [Real.coe_toNNReal r (hs1.trans hr.1.le)]
  refine intervalIntegral.integral_mono_on h12 I1' (I2.const_mul _) fun r hr => ?_
  rw [Real.coe_toNNReal r (hs1.trans hr.1), ← integral_neg, ← integral_const_mul]
  have cZ := cora_bi (P := P) (hZm.comp measurable_prodMk_left) (fun ω => hZb r ω hr.1 hr.2)
  have cY := cora_bi (P := P) (hYm.comp measurable_prodMk_left) (fun ω => hYb r ω hr.1 hr.2)
  refine integral_mono cZ.neg (cY.const_mul _) fun ω => ?_
  have a := mul_le_mul_of_nonneg_left (cora_pt h h2 x (hs1.trans hr.1) hr.2 ω)
    (Real.exp_pos (-XX u t x r ω)).le
  change Real.exp (-XX u t x r ω) * (A r ω - 1 / 2 * Γ r ω) ≤
    Real.exp (-XX u t x r ω) * (1 / 2 * J r ω) at a
  change -(-Real.exp (-XX u t x r ω) * A r ω + 1 / 2 * (Real.exp (-XX u t x r ω) * Γ r ω)) ≤
    1 / 2 * (Real.exp (-XX u t x r ω) * J r ω)
  linarith

/-! ### A singular quadratic estimate -/

private lemma corb_mul_le {a b : ℝ} (h : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right h hb0).trans (by rwa [one_mul])

private lemma corb_sqrt_even {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) : √(ρ ^ (2 * n)) = ρ ^ n := by
  rw [mul_comm, pow_mul, Real.sqrt_sq (by positivity)]

private lemma corb_kernel {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (x y a : ℝ)
    (hya : |y - a| < 4 * ρ ^ 6) : heatKernel (ρ ^ 12) (y - a) ≤
      (2 * Real.exp 36 / ρ * Real.exp (9 / 32 * ((x - y) ^ 2 / ρ ^ 10))) *
        heatKernel (2 * ρ ^ 10 + ρ ^ 12) (x - a) := by
  have h12 : ρ ^ 12 ≤ ρ ^ 10 := pow_le_pow_of_le_one hρ.le hρ1 (by norm_num)
  have hp10 : 0 < ρ ^ 10 := by positivity
  have hp12 : 0 < ρ ^ 12 := by positivity
  have hpi := Real.pi_pos
  have h1 := hk_le hp12 (y - a)
  have hs1 : √(2 * Real.pi * ρ ^ 12) = √(2 * Real.pi) * ρ ^ 6 := by
    rw [Real.sqrt_mul (by positivity), corb_sqrt_even hρ 6]
  have hs2 : √(2 * Real.pi * (2 * ρ ^ 10 + ρ ^ 12)) ≤ √(2 * Real.pi) * (2 * ρ ^ 5) := by
    rw [Real.sqrt_mul (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : (2 * ρ ^ 5) ^ 2 = 4 * ρ ^ 10 := by ring
    linarith
  have hsq : (y - a) ^ 2 ≤ 16 * ρ ^ 12 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hya.le 2
    rw [sq_abs] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have hexp : (x - a) ^ 2 / (2 * (2 * ρ ^ 10 + ρ ^ 12)) ≤ 36 + 9 / 32 * ((x - y) ^ 2 / ρ ^ 10) := by
    have h3 : (x - a) ^ 2 ≤ 9 / 8 * (x - y) ^ 2 + 144 * ρ ^ 10 := by
      nlinarith [sq_nonneg ((x - y) - 8 * (y - a))]
    calc (x - a) ^ 2 / (2 * (2 * ρ ^ 10 + ρ ^ 12)) ≤ (x - a) ^ 2 / (4 * ρ ^ 10) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      _ ≤ (9 / 8 * (x - y) ^ 2 + 144 * ρ ^ 10) / (4 * ρ ^ 10) := by gcongr
      _ = _ := by field_simp; ring
  have hk : heatKernel (2 * ρ ^ 10 + ρ ^ 12) (x - a) =
      Real.exp (-((x - a) ^ 2 / (2 * (2 * ρ ^ 10 + ρ ^ 12)))) /
        √(2 * Real.pi * (2 * ρ ^ 10 + ρ ^ 12)) := by
    rw [heatKernel, ite_eq_right (by positivity), neg_div]
  rw [hs1] at h1
  refine h1.trans ?_
  have hlow : Real.exp (-(36 + 9 / 32 * ((x - y) ^ 2 / ρ ^ 10))) / (√(2 * Real.pi) * (2 * ρ ^ 5)) ≤
      heatKernel (2 * ρ ^ 10 + ρ ^ 12) (x - a) := by
    rw [hk]
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (neg_le_neg hexp))
      (Real.sqrt_pos.2 (by positivity)) hs2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hlow (by positivity))
  have hsp : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  rw [Real.exp_neg, Real.exp_add]
  have := Real.exp_pos (9 / 32 * ((x - y) ^ 2 / ρ ^ 10))
  have := Real.exp_pos 36
  field_simp

private lemma corb_lower {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {g : ℝ → ℝ} (hg : Measurable g)
    (hgm : ∀ y, g y ∈ Icc (0 : ℝ) 1) (x y : ℝ) (hN : 1 / 4 ≤ ha (ρ ^ 12) g y) :
    (1 / 4 * Real.exp (-18)) ^ 2 * ρ * Real.exp (-(9 / 32 * ((x - y) ^ 2 / ρ ^ 10))) ≤
      ha (2 * ρ ^ 10 + ρ ^ 12) g x := by
  have hp10 : 0 < ρ ^ 10 := by positivity
  have hp12 : 0 < ρ ^ 12 := by positivity
  set R := 2 * Real.exp 36 / ρ * Real.exp (9 / 32 * ((x - y) ^ 2 / ρ ^ 10)) with hR
  have hR0 : 0 < R := by positivity
  have hS : MeasurableSet {a : ℝ | 4 * ρ ^ 6 ≤ |y - a|} :=
    measurableSet_le measurable_const (measurable_const.sub measurable_id).abs
  have hgb : ∀ᵐ a : ℝ, ‖g a‖ ≤ 1 := Eventually.of_forall fun a => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hgm a).1]; exact (hgm a).2
  have hi1 := (hk_integrable (2 * ρ ^ 10 + ρ ^ 12) x).mul_bdd hg.aestronglyMeasurable hgb
  have hi2 := (hk_integrable (ρ ^ 12) y).indicator hS
  have ht := hk_tail hp12 y (4 * ρ ^ 6) (by positivity)
  have e16 : ρ ^ 12 / (4 * ρ ^ 6) ^ 2 = 1 / 16 := by field_simp; norm_num
  rw [e16] at ht
  have hle : ha (ρ ^ 12) g y ≤ 1 / 16 + R * ha (2 * ρ ^ 10 + ρ ^ 12) g x := by
    rw [ha, ite_eq_right hp12.ne', ha, ite_eq_right (by positivity), ← integral_const_mul]
    calc _ ≤ ∫ a, ({a : ℝ | 4 * ρ ^ 6 ≤ |y - a|}.indicator (fun a => heatKernel (ρ ^ 12) (y - a)) a
            + R * (heatKernel (2 * ρ ^ 10 + ρ ^ 12) (x - a) * g a)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun a =>
            mul_nonneg (hk_nonneg _ _) (hgm a).1) (hi2.add (hi1.const_mul R))
            (Eventually.of_forall fun a => ?_)
          have hn1 : 0 ≤ R * (heatKernel (2 * ρ ^ 10 + ρ ^ 12) (x - a) * g a) :=
            mul_nonneg hR0.le (mul_nonneg (hk_nonneg _ _) (hgm a).1)
          by_cases hc : 4 * ρ ^ 6 ≤ |y - a|
          · simp only [indicator, mem_ofPred_eq, hc, ite_true]
            have := mul_le_of_le_one_right (hk_nonneg (ρ ^ 12) (y - a)) (hgm a).2
            linarith
          · simp only [indicator, mem_ofPred_eq, hc, ite_false, zero_add]
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (corb_kernel hρ hρ1 x y a (not_le.1 hc)) (hgm a).1
      _ = (∫ a in {a : ℝ | 4 * ρ ^ 6 ≤ |y - a|}, heatKernel (ρ ^ 12) (y - a)) +
            ∫ a, R * (heatKernel (2 * ρ ^ 10 + ρ ^ 12) (x - a) * g a) := by
          rw [integral_add hi2 (hi1.const_mul R), integral_indicator hS]
      _ ≤ _ := by linarith
  have h3 : 3 / 16 ≤ R * ha (2 * ρ ^ 10 + ρ ^ 12) g x := by linarith
  have h4 : (1 / 4 * Real.exp (-18)) ^ 2 * ρ * Real.exp (-(9 / 32 * ((x - y) ^ 2 / ρ ^ 10))) =
      1 / 8 / R := by
    rw [hR, Real.exp_neg, Real.exp_neg, show (36 : ℝ) = 18 + 18 by norm_num, Real.exp_add]
    have := Real.exp_pos (9 / 32 * ((x - y) ^ 2 / ρ ^ 10))
    have := Real.exp_pos 18
    field_simp
    norm_num
  rw [h4, div_le_iff₀ hR0]
  linarith

private lemma corb_exp_le {w : ℝ} (hw : 0 < w) : Real.exp (-(w ^ 2 / 2)) ≤ 8 / w ^ 3 := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have := Real.quadratic_le_exp_of_nonneg (x := w ^ 2 / 2) (by positivity)
  nlinarith [sq_nonneg (w ^ 2 - w), sq_nonneg (w - 1), sq_nonneg (w ^ 2 - 1)]

private lemma corb_pt {K Y M M0 : ℝ} (hK : 0 ≤ K) (hM0 : 0 < M0) (hM : M0 ≤ M) (hY : 0 ≤ Y) :
    Real.exp (-(K * Y)) ≤ Real.exp (-(K * M0 / 2)) + 4 / M0 ^ 2 * ((M0 / M) ^ 2 * (Y - M) ^ 2) := by
  have hMp : 0 < M := hM0.trans_le hM
  have e : 4 / M0 ^ 2 * ((M0 / M) ^ 2 * (Y - M) ^ 2) = 4 * (Y - M) ^ 2 / M ^ 2 := by field_simp
  rw [e]
  rcases le_or_gt (M / 2) Y with h1 | h1
  · have : Real.exp (-(K * Y)) ≤ Real.exp (-(K * M0 / 2)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have := mul_le_mul_of_nonneg_left (show M0 / 2 ≤ Y by linarith) hK
      linarith
    have : 0 ≤ 4 * (Y - M) ^ 2 / M ^ 2 := by positivity
    linarith
  · have h2 : 1 ≤ 4 * (Y - M) ^ 2 / M ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h3 : Real.exp (-(K * Y)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hK hY])
    have := Real.exp_pos (-(K * M0 / 2))
    linarith

private lemma corb_ww {r : ℝ} (hr : 0 < r) (y : ℝ) :
    ww r y = 14 * √(2 * Real.pi * (2 * r)) / r * heatKernel (2 * r) y := by
  have : 0 < √(2 * Real.pi * (2 * r)) := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
  rw [ww, heatKernel, ite_eq_right (by positivity), show 2 * (2 * r) = 4 * r by ring]
  field_simp

private lemma corb_K {r : ℝ} (hr : 0 < r) : 1 / √r ≤ 14 * √(2 * Real.pi * (2 * r)) / r := by
  have h1 : √r ≤ √(2 * Real.pi * (2 * r)) :=
    Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  have h2 : 0 < √r := Real.sqrt_pos.2 hr
  rw [div_le_div_iff₀ h2 hr]
  nlinarith [Real.mul_self_sqrt hr.le]

private lemma corb_ha_one_sub {ρ : ℝ} (hρ : 0 ≤ ρ) {g : ℝ → ℝ} (hg : Measurable g)
    (hgm : ∀ y, g y ∈ Icc (0 : ℝ) 1) (x : ℝ) : ha ρ (fun y => 1 - g y) x = 1 - ha ρ g x := by
  unfold ha
  split_ifs with h0
  · rfl
  · have hp : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm h0)
    have hi : Integrable (fun y => heatKernel ρ (x - y) * g y) :=
      (hk_integrable ρ x).mul_bdd hg.aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hgm y).1]; exact (hgm y).2)
    conv_rhs => rw [← hk_integral hp x, ← integral_sub (hk_integrable ρ x) hi]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    ring

private lemma corb_ha_meas {Ω : Type*} [MeasurableSpace Ω] {φ : ℝ → Ω → ℝ}
    (hm : ∀ a, Measurable (φ a)) (hc : ∀ ω, Continuous fun a => φ a ω) (ρ x : ℝ) :
    Measurable (fun ω => ha ρ (fun a => φ a ω) x) := by
  unfold ha
  split_ifs with h0
  · exact hm x
  · have hj : Measurable (fun p : (ℝ≥0 × ℝ) × Ω => φ p.1.2 p.2) :=
      field_meas (u := fun _ a ω => φ a ω) (fun _ a => hm a) (fun ω => (hc ω).comp continuous_snd)
    have hj' : Measurable (fun p : Ω × ℝ => φ p.2 p.1) :=
      hj.comp (((measurable_const (a := (0 : ℝ≥0))).prodMk measurable_snd).prodMk measurable_fst)
    have hk : Measurable (fun p : Ω × ℝ => heatKernel ρ (x - p.2)) :=
      (hk_cont ρ).measurable.comp (measurable_const.sub measurable_snd)
    exact (StronglyMeasurable.integral_prod_right (hk.mul hj').stronglyMeasurable).measurable

private lemma corb_swap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → Ω → ℝ} (hm : ∀ a, Measurable (φ a)) (hc : ∀ ω, Continuous fun a => φ a ω)
    (hb : ∀ a ω, |φ a ω| ≤ 1) {G : Ω → ℝ} (hG : Measurable G) (hGb : ∀ ω, |G ω| ≤ 1) {ρ : ℝ}
    (hρ : 0 < ρ) (x : ℝ) : ∫ ω, G ω * ha ρ (fun a => φ a ω) x ∂P =
      ∫ a, heatKernel ρ (x - a) * ∫ ω, G ω * φ a ω ∂P := by
  have hj : Measurable (fun p : (ℝ≥0 × ℝ) × Ω => φ p.1.2 p.2) :=
    field_meas (u := fun _ a ω => φ a ω) (fun _ a => hm a) (fun ω => (hc ω).comp continuous_snd)
  have hj' : Measurable (fun p : ℝ × Ω => G p.2 * φ p.1 p.2) :=
    (hG.comp measurable_snd).mul
      (hj.comp (((measurable_const (a := (0 : ℝ≥0))).prodMk measurable_fst).prodMk measurable_snd))
  have hi : Integrable (fun p : ℝ × Ω => heatKernel ρ (x - p.1) * (G p.2 * φ p.1 p.2))
      (volume.prod P) := by
    have h1 : Integrable (fun p : ℝ × Ω => heatKernel ρ (x - p.1) * (1 : ℝ)) (volume.prod P) :=
      (hk_integrable ρ x).mul_prod (integrable_const (1 : ℝ))
    simp only [mul_one] at h1
    refine h1.mul_bdd (c := 1) hj'.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact corb_mul_le (hGb _) (abs_nonneg _) (hb _ _)
  calc ∫ ω, G ω * ha ρ (fun a => φ a ω) x ∂P
      = ∫ ω, (∫ a, heatKernel ρ (x - a) * (G ω * φ a ω)) ∂P := by
        congr 1; ext ω
        rw [ha, ite_eq_right hρ.ne', ← integral_const_mul]
        congr 1; ext a; ring
    _ = ∫ a, ∫ ω, heatKernel ρ (x - a) * (G ω * φ a ω) ∂P := by
        exact (integral_integral_swap
          (f := fun a ω => heatKernel ρ (x - a) * (G ω * φ a ω)) hi).symm
    _ = _ := by congr 1; ext a; rw [integral_const_mul]

section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {u : ℝ≥0 → ℝ → Ω → ℝ} {f : ℝ → ℝ}

private lemma corb_m (h : Sol (fun _ => 0) f P F u) (t : ℝ≥0) (x : ℝ) : Measurable (u t x) :=
  (h.adapted t x).mono (F.le t) le_rfl

private lemma corb_c (h : Sol (fun _ => 0) f P F u) (t : ℝ≥0) (ω : Ω) :
    Continuous fun x => u t x ω :=
  (h.cont ω).comp (continuous_const.prodMk continuous_id)

private lemma corb_ab (h : Sol (fun _ => 0) f P F u) (t : ℝ≥0) (x : ℝ) (ω : Ω) :
    |u t x ω| ≤ 1 := by
  rw [abs_of_nonneg (h.mem t x ω).1]; exact (h.mem t x ω).2

private lemma corb_ha01 (h : Sol (fun _ => 0) f P F u) (t : ℝ≥0) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℝ)
    (ω : Ω) : ha ρ (fun y => u t y ω) x ∈ Icc (0 : ℝ) 1 :=
  ha_mem hρ (corb_c h t ω).measurable (fun y => h.mem t y ω) x

private lemma corb_int [IsProbabilityMeasure P] {G : Ω → ℝ} (hG : Measurable G) {C : ℝ}
    (hb : ∀ ω, |G ω| ≤ C) : Integrable G P :=
  Integrable.of_bound hG.aestronglyMeasurable C (Eventually.of_forall hb)

private lemma corb_R1 (h : Sol (fun _ => 0) f P F u) {T : ℝ} (x : ℝ) {s s' : ℝ≥0} (hT : 0 < T)
    (hs : s ≤ s') (hs' : (s' : ℝ) ≤ T) {G : Ω → ℝ} (hG : Measurable[F s] G)
    (hGb : ∀ ω, |G ω| ≤ 1) :
    ∫ ω, G ω * ha (T - s') (fun y => u s' y ω) x ∂P =
      ∫ ω, G ω * ha (T - s) (fun y => u s y ω) x ∂P := by
  have := h.prob
  have hG' : Measurable G := hG.mono (F.le s) le_rfl
  have hss : (s : ℝ) ≤ s' := by exact_mod_cast hs
  have key : ∀ (q : ℝ≥0), (q : ℝ) ≤ T →
      Integrable (fun ω => G ω * ha (T - q) (fun y => u q y ω) x) P := fun q hq => by
    refine corb_int (C := 1) (hG'.mul (corb_ha_meas (corb_m h q) (corb_c h q) _ _)) fun ω => ?_
    have h2 := corb_ha01 h q (ρ := T - q) (by linarith) x ω
    rw [abs_mul]
    exact corb_mul_le (hGb _) (abs_nonneg _) (by rw [abs_of_nonneg h2.1]; exact h2.2)
  have h1 := h.R1 T x s s' hT hs hs' G hG hGb
  simp only [mul_zero, integral_zero, intervalIntegral.integral_zero, mul_sub] at h1
  rw [integral_sub (key s' hs') (key s (hss.trans hs'))] at h1
  linarith

private lemma corb_R2 (h : Sol (fun _ => 0) f P F u) {T : ℝ} (x : ℝ) {s s' : ℝ≥0} (hT : 0 < T)
    (hs : s ≤ s') (hs' : (s' : ℝ) ≤ T) {G : Ω → ℝ} (hG : Measurable[F s] G)
    (hGb : ∀ ω, |G ω| ≤ 1) :
    ∫ ω, G ω * (ha (T - s') (fun y => u s' y ω) x - ha (T - s) (fun y => u s y ω) x) ^ 2 ∂P =
      ∫ r in (s : ℝ)..s', ∫ y, heatKernel (T - r) (x - y) * heatKernel (T - r) (x - y) *
        ∫ ω, G ω * (u r.toNNReal y ω * (1 - u r.toNNReal y ω)) ∂P := by
  rw [← h.R2 T x x s s' hT hs hs' G hG hGb]
  simp only [mul_zero, integral_zero, intervalIntegral.integral_zero, sub_zero, sq]

private lemma corb_mean {ε : ℝ} (h : Sol (fun _ => 0) (fun _ => 1 - ε) P F u) (t : ℝ≥0) (y : ℝ) :
    ∫ ω, (1 - u t y ω) ∂P = ε := by
  have := h.prob
  have h0 : ∀ a, ∫ ω, u 0 a ω ∂P = 1 - ε := fun a => by
    rw [integral_congr_ae (h.init a)]; simp
  have h1 : ∫ ω, u t y ω ∂P = 1 - ε := by
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from zero_le) with ht | ht
    · rw [← ht]; exact h0 y
    · have ht' : (0 : ℝ) < t := by exact_mod_cast ht
      have h2 := corb_R1 h y ht' (s := 0) (s' := t) zero_le le_rfl
        (G := fun _ => 1) measurable_const (by simp)
      simp only [sub_self, NNReal.coe_zero, sub_zero] at h2
      rw [corb_swap (corb_m h 0) (corb_c h 0) (corb_ab h 0) measurable_const (by simp) ht'] at h2
      simp only [one_mul, h0, integral_mul_const, hk_integral ht'] at h2
      simpa [ha] using h2
  rw [integral_sub (integrable_const _) (corb_int (corb_m h t y) (corb_ab h t y)), h1]; simp

private lemma corb_first {ε : ℝ} (hε : 0 ≤ ε) (h : Sol (fun _ => 0) (fun _ => 1 - ε) P F u)
    {s s' : ℝ≥0} (hs0 : 0 < s') (hs : s ≤ s') (y : ℝ) :
    ∫ ω, (u s' y ω - ha (s' - s) (fun a => u s a ω) y) ^ 2 ∂P ≤ 2 * ε * √((s' : ℝ) - s) := by
  have := h.prob
  have hs0' : (0 : ℝ) < s' := by exact_mod_cast hs0
  have hss : (s : ℝ) ≤ s' := by exact_mod_cast hs
  have h2 := corb_R2 h y hs0' hs le_rfl (G := fun _ => 1) measurable_const (by simp)
  have e0 : ∀ ω, ha ((s' : ℝ) - s') (fun y => u s' y ω) y = u s' y ω := fun ω => by simp [ha]
  simp only [e0, one_mul] at h2
  rw [h2]
  have hrp : IntervalIntegrable (fun q : ℝ => q ^ (-(1/2) : ℝ)) volume 0 ((s' : ℝ) - s) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hgi : IntervalIntegrable (fun q : ℝ => ε * ((s' : ℝ) - q) ^ (-(1/2) : ℝ)) volume s s' := by
    have := (hrp.comp_sub_left (s' : ℝ)).const_mul ε
    simpa using this.symm
  have hval : ∫ q in (s : ℝ)..s', ε * ((s' : ℝ) - q) ^ (-(1/2) : ℝ) = 2 * ε * √((s' : ℝ) - s) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun q : ℝ => q ^ (-(1/2) : ℝ)) (s' : ℝ), sub_self,
      integral_rpow (Or.inl (by norm_num)), Real.sqrt_eq_rpow]
    norm_num
    ring
  rw [← hval]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hss (Eventually.of_forall fun q hq => ?_) hgi
  have hE : ∀ a, 0 ≤ ∫ ω, u q.toNNReal a ω * (1 - u q.toNNReal a ω) ∂P ∧
      ∫ ω, u q.toNNReal a ω * (1 - u q.toNNReal a ω) ∂P ≤ ε := fun a => by
    have hb := fun ω => h.mem q.toNNReal a ω
    constructor
    · exact integral_nonneg fun ω => mul_nonneg (hb ω).1 (by linarith [(hb ω).2])
    · rw [← corb_mean h q.toNNReal a]
      refine integral_mono_of_nonneg
        (Eventually.of_forall fun ω => mul_nonneg (hb ω).1 (by linarith [(hb ω).2])) ?_
        (Eventually.of_forall fun ω => ?_)
      · exact (integrable_const _).sub (corb_int (corb_m h _ a) (corb_ab h _ a))
      · exact mul_le_of_le_one_left (by linarith [(hb ω).2]) (hb ω).2
  rcases eq_or_lt_of_le hq.2 with hqe | hql
  · rw [hqe]
    simp only [sub_self, heatKernel, ite_true, zero_mul, integral_zero, norm_zero]
    exact mul_nonneg hε (Real.rpow_nonneg le_rfl _)
  · have hτ : 0 < (s' : ℝ) - q := by linarith
    set τ := (s' : ℝ) - q with hτd
    have hsq := hk_sq hτ y y
    have hi : Integrable (fun a => heatKernel τ (y - a) * heatKernel τ (y - a)) := by
      refine Integrable.of_integral_ne_zero ?_
      rw [hsq]; exact (hk_pos (by linarith) _).ne'
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun a =>
      mul_nonneg (mul_nonneg (hk_nonneg _ _) (hk_nonneg _ _)) (hE a).1)]
    calc _ ≤ ∫ a, heatKernel τ (y - a) * heatKernel τ (y - a) * ε := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun a =>
            mul_nonneg (mul_nonneg (hk_nonneg _ _) (hk_nonneg _ _)) (hE a).1) (hi.mul_const ε)
            (Eventually.of_forall fun a => ?_)
          exact mul_le_mul_of_nonneg_left (hE a).2 (mul_nonneg (hk_nonneg _ _) (hk_nonneg _ _))
      _ = ε * heatKernel (2 * τ) (y - y) := by rw [integral_mul_const, hsq]; ring
      _ ≤ ε * τ ^ (-(1/2) : ℝ) := by
          refine mul_le_mul_of_nonneg_left ((hk_le_one_div_sqrt (by linarith) _).trans ?_) hε
          rw [Real.rpow_neg hτ.le, ← Real.sqrt_eq_rpow, one_div]
          exact inv_anti₀ (Real.sqrt_pos.2 hτ) (Real.sqrt_le_sqrt (by linarith))

private lemma corb_second (h : Sol (fun _ => 0) f P F u) {s s' : ℝ≥0} (hs : s ≤ s') {r : ℝ}
    (hr : 0 < r) (x : ℝ) {G : Ω → ℝ} (hG : Measurable[F s] G) (hG0 : ∀ ω, 0 ≤ G ω)
    (hG1 : ∀ ω, G ω ≤ 1) :
    ∫ ω, G ω * (ha (2 * r) (fun y => u s' y ω) x -
        ha (2 * r + (s' - s)) (fun y => u s y ω) x) ^ 2 ∂P ≤
      ((s' : ℝ) - s) / √r * ∫ ω, G ω * (1 - ha (2 * r + (s' - s)) (fun y => u s y ω) x) ∂P := by
  have := h.prob
  have hss : (s : ℝ) ≤ s' := by exact_mod_cast hs
  have hGb : ∀ ω, |G ω| ≤ 1 := fun ω => by rw [abs_of_nonneg (hG0 ω)]; exact hG1 ω
  have hG' : Measurable G := hG.mono (F.le s) le_rfl
  have hGi : Integrable G P := corb_int hG' hGb
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hT : 0 < (s' : ℝ) + 2 * r := by linarith
  have h2 := corb_R2 h x hT hs (by linarith) hG hGb
  rw [show (s' : ℝ) + 2 * r - s' = 2 * r by ring,
    show (s' : ℝ) + 2 * r - s = 2 * r + (s' - s) by ring] at h2
  rw [h2]
  set I := ∫ ω, G ω * (1 - ha (2 * r + (s' - s)) (fun y => u s y ω) x) ∂P with hI
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  have hfin : ((s' : ℝ) - s) / √r * I = 1 / √r * I * |(s' : ℝ) - s| := by
    rw [abs_of_nonneg (by linarith)]; ring
  rw [hfin]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun q hq => ?_
  rw [uIoc_of_le hss] at hq
  have hq0 : 0 ≤ q := hs0.trans hq.1.le
  have hqc : ((q.toNNReal : ℝ≥0) : ℝ) = q := Real.coe_toNNReal q hq0
  set Q := q.toNNReal with hQ
  set τ := (s' : ℝ) + 2 * r - q with hτd
  have hτ : 0 < τ := by linarith [hq.2]
  have hb := fun a ω => h.mem Q a ω
  have hint : ∀ a, Integrable (fun ω => G ω * (1 - u Q a ω)) P := fun a =>
    corb_int (C := 1) (hG'.mul (measurable_const.sub (corb_m h Q a))) fun ω => by
      rw [abs_mul]
      exact corb_mul_le (hGb _) (abs_nonneg _) (abs_le.2 ⟨by linarith [(hb a ω).2],
        by linarith [(hb a ω).1]⟩)
  have hE0 : ∀ a, 0 ≤ ∫ ω, G ω * (u Q a ω * (1 - u Q a ω)) ∂P := fun a =>
    integral_nonneg fun ω => mul_nonneg (hG0 ω) (mul_nonneg (hb a ω).1 (by linarith [(hb a ω).2]))
  have hE : ∀ a, ∫ ω, G ω * (u Q a ω * (1 - u Q a ω)) ∂P ≤ ∫ ω, G ω * (1 - u Q a ω) ∂P :=
    fun a => integral_mono_of_nonneg (Eventually.of_forall fun ω =>
      mul_nonneg (hG0 ω) (mul_nonneg (hb a ω).1 (by linarith [(hb a ω).2]))) (hint a)
      (Eventually.of_forall fun ω => mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (by linarith [(hb a ω).2]) (hb a ω).2) (hG0 ω))
  have hEb : ∀ a, |∫ ω, G ω * (1 - u Q a ω) ∂P| ≤ 1 := fun a => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun ω => ?_)).trans
      (by simp)
    rw [Real.norm_eq_abs, abs_mul]
    exact corb_mul_le (hGb _) (abs_nonneg _) (abs_le.2 ⟨by linarith [(hb a ω).2],
        by linarith [(hb a ω).1]⟩)
  have hEm : Measurable (fun a => ∫ ω, G ω * (1 - u Q a ω) ∂P) := by
    have hj := field_meas (u := fun _ a ω => u Q a ω) (fun _ a => corb_m h Q a)
      (fun ω => (corb_c h Q ω).comp continuous_snd)
    have hj' : Measurable (fun p : ℝ × Ω => G p.2 * (1 - u Q p.1 p.2)) :=
      (hG'.comp measurable_snd).mul (measurable_const.sub
        (hj.comp (((measurable_const (a :=
            (0 : ℝ≥0))).prodMk measurable_fst).prodMk measurable_snd)))
    exact (StronglyMeasurable.integral_prod_right hj'.stronglyMeasurable).measurable
  have hkI : ∫ a, heatKernel τ (x - a) * ∫ ω, G ω * (1 - u Q a ω) ∂P = I := by
    rw [← corb_swap (φ := fun a ω => 1 - u Q a ω) (fun a => measurable_const.sub (corb_m h Q a))
      (fun ω => continuous_const.sub (corb_c h Q ω)) (fun a ω => abs_le.2
        ⟨by linarith [(hb a ω).2], by linarith [(hb a ω).1]⟩) hG' hGb hτ x]
    have e1 := corb_R1 h x (T := s' + 2 * r) (s := s) (s' := Q) hT
      (by rw [← NNReal.coe_le_coe, hqc]; exact hq.1.le) (by rw [hqc]; linarith) hG hGb
    rw [hqc, show (s' : ℝ) + 2 * r - s = 2 * r + (s' - s) by ring] at e1
    have key : ∀ (q : ℝ≥0) (ρ : ℝ), 0 ≤ ρ →
        Integrable (fun ω => G ω * ha ρ (fun y => u q y ω) x) P := fun q ρ hρ => by
      refine corb_int (C := 1) (hG'.mul (corb_ha_meas (corb_m h q) (corb_c h q) _ _)) fun ω => ?_
      have h2 := corb_ha01 h q hρ x ω
      rw [abs_mul]
      exact corb_mul_le (hGb _) (abs_nonneg _) (by rw [abs_of_nonneg h2.1]; exact h2.2)
    simp only [hI, corb_ha_one_sub hτ.le (corb_c h Q _).measurable (fun y => h.mem Q y _), mul_sub,
      mul_one]
    rw [integral_sub hGi (key Q τ hτ.le), integral_sub hGi (key s _ (by linarith)), e1]
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun a =>
      mul_nonneg (mul_nonneg (hk_nonneg _ _) (hk_nonneg _ _)) (hE0 a)), ← hkI, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun a =>
      mul_nonneg (mul_nonneg (hk_nonneg _ _) (hk_nonneg _ _)) (hE0 a)) ?_
      (Eventually.of_forall fun a => ?_)
  · exact ((hk_integrable τ x).mul_bdd hEm.aestronglyMeasurable
      (Eventually.of_forall hEb)).const_mul _
  · have hk1 : heatKernel τ (x - a) ≤ 1 / √r := (hk_le_one_div_sqrt hτ _).trans
      (one_div_le_one_div_of_le (Real.sqrt_pos.2 hr) (Real.sqrt_le_sqrt (by linarith [hq.2])))
    calc _ ≤ (1 / √r * heatKernel τ (x - a)) * ∫ ω, G ω * (1 - u Q a ω) ∂P :=
          mul_le_mul (mul_le_mul_of_nonneg_right hk1 (hk_nonneg _ _)) (hE a) (hE0 a)
            (mul_nonneg (by positivity) (hk_nonneg _ _))
      _ = _ := by ring

private lemma corb_XX (h : Sol (fun _ => 0) f P F u) (s : ℝ≥0) {t r : ℝ} (hr : 0 < r)
    (htr : t - s = r) (x : ℝ) (ω : Ω) : XX u t x s ω =
      14 * √(2 * Real.pi * (2 * r)) / r * (1 - ha (2 * r) (fun y => u s y ω) x) := by
  rw [← corb_ha_one_sub (by positivity) (corb_c h s ω).measurable (fun y => h.mem s y ω), XX, ha,
    ite_eq_right (by positivity), ← integral_const_mul, htr, Real.toNNReal_coe]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [corb_ww hr, mul_assoc]

private lemma corb_ptw {ε : ℝ} (hε : 0 ≤ ε) (h : Sol (fun _ => 0) (fun _ => 1 - ε) P F u)
    {s s' : ℝ≥0} (hs0 : 0 < s') (hs : s ≤ s') {ρ t : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hss : (s' : ℝ) - s = ρ ^ 12) (ht : t - s' = ρ ^ 10) (x y : ℝ) {l : ℝ}
    (hl : l = 1 / 4 * Real.exp (-18)) :
    ∫ ω, Set.indicator {ω | u s' y ω < 1 / 2} (fun ω => Real.exp (-XX u t x s' ω)) ω ∂P ≤
      (32 + 32 / l ^ 3 + 16 / l ^ 2) * ε * ρ ^ 6 *
        Real.exp (27 / 64 * ((x - y) ^ 2 / ρ ^ 10)) := by
  have := h.prob
  have hl0 : 0 < l := by rw [hl]; positivity
  have hr : 0 < ρ ^ 10 := by positivity
  have hsr : √(ρ ^ 10) = ρ ^ 5 := corb_sqrt_even hρ 5
  have hsh : √(ρ ^ 12) = ρ ^ 6 := corb_sqrt_even hρ 6
  set z := (x - y) ^ 2 / ρ ^ 10 with hz
  have hz0 : 0 ≤ z := by positivity
  set M0 := l ^ 2 * ρ * Real.exp (-(9 / 32 * z)) with hM0
  have hM0p : 0 < M0 := by positivity
  set Y : Ω → ℝ := fun ω => ha (2 * ρ ^ 10) (fun a => u s' a ω) x with hY
  set M : Ω → ℝ := fun ω => ha (2 * ρ ^ 10 + ρ ^ 12) (fun a => u s a ω) x with hM
  set N : Ω → ℝ := fun ω => ha (ρ ^ 12) (fun a => u s a ω) y with hN
  have hMF : Measurable[F s] M := @corb_ha_meas Ω (F s) _ (h.adapted s) (corb_c h s) _ _
  have hNF : Measurable[F s] N := @corb_ha_meas Ω (F s) _ (h.adapted s) (corb_c h s) _ _
  have hMm : Measurable M := hMF.mono (F.le s) le_rfl
  have hNm : Measurable N := hNF.mono (F.le s) le_rfl
  have hYm : Measurable Y := corb_ha_meas (corb_m h s') (corb_c h s') _ _
  have hM1 : ∀ ω, M ω ∈ Icc (0 : ℝ) 1 := corb_ha01 h s (by positivity) x
  have hN1 : ∀ ω, N ω ∈ Icc (0 : ℝ) 1 := corb_ha01 h s (by positivity) y
  have hY1 : ∀ ω, Y ω ∈ Icc (0 : ℝ) 1 := corb_ha01 h s' (by positivity) x
  set A : Set Ω := {ω | 1 / 4 ≤ 1 - N ω} with hA
  have hAF : MeasurableSet[F s] A :=
    (measurable_const.sub hNF) measurableSet_Ici
  have hAm : MeasurableSet A := F.le s _ hAF
  have hlow : ∀ ω ∈ A, M0 ≤ 1 - M ω := fun ω hω => by
    have hgm : ∀ a, 1 - u s a ω ∈ Icc (0 : ℝ) 1 := fun a =>
      ⟨by linarith [(h.mem s a ω).2], by linarith [(h.mem s a ω).1]⟩
    have h1 := corb_lower hρ hρ1 (g := fun a => 1 - u s a ω)
      (measurable_const.sub (corb_c h s ω).measurable) hgm x y
    rw [corb_ha_one_sub (by positivity) (corb_c h s ω).measurable (fun a => h.mem s a ω),
      corb_ha_one_sub (by positivity) (corb_c h s ω).measurable (fun a => h.mem s a ω), ← hl] at h1
    exact h1 hω
  set G : Ω → ℝ := A.indicator (fun ω => (M0 / (1 - M ω)) ^ 2) with hG
  have hGF : Measurable[F s] G :=
    Measurable.indicator ((measurable_const.div (measurable_const.sub hMF)).pow_const 2) hAF
  have hG0 : ∀ ω, 0 ≤ G ω := fun ω => indicator_nonneg (fun _ _ => sq_nonneg _) ω
  have hG1 : ∀ ω, G ω ≤ 1 := fun ω => by
    by_cases hω : ω ∈ A
    · rw [hG, indicator_of_mem hω]
      have h1 := hlow ω hω
      have h2 : 0 < 1 - M ω := hM0p.trans_le h1
      exact pow_le_one₀ (by positivity) ((div_le_one h2).2 h1)
    · rw [hG, indicator_of_notMem hω]; exact zero_le_one
  have hGm : Measurable G := hGF.mono (F.le s) le_rfl
  have hE2 := corb_second h hs hr x hGF hG0 hG1
  have hE1 := corb_first hε h hs0 hs y
  rw [hss, hsr] at hE2
  rw [hss, hsh] at hE1
  have hNe : ∫ ω, (1 - N ω) ∂P = ε := by
    have hs0' : (0 : ℝ) < s' := by exact_mod_cast hs0
    have h2 := corb_R1 h y hs0' hs le_rfl (G := fun _ => 1) measurable_const (by simp)
    simp only [one_mul, hss, sub_self] at h2
    rw [integral_sub (integrable_const _) (corb_int (C := 1) hNm fun ω => by
      rw [abs_of_nonneg (hN1 ω).1]; exact (hN1 ω).2), ← h2, ← corb_mean h s' y,
      integral_sub (integrable_const _) (corb_int (corb_m h s' y) (corb_ab h s' y))]
    simp [ha]
  have hPA : P.real A ≤ 4 * ε := by
    rw [← hNe, ← integral_const_mul, ← integral_indicator_one hAm]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω =>
      indicator_nonneg (fun _ _ => zero_le_one) ω) (corb_int (C := 4)
      (measurable_const.mul (measurable_const.sub hNm)) fun ω => ?_)
      (Eventually.of_forall fun ω => ?_)
    · rw [abs_le]; constructor <;> linarith [(hN1 ω).1, (hN1 ω).2]
    · by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω]
        have : 1 / 4 ≤ 1 - N ω := hω
        simp only [Pi.one_apply]; linarith
      · rw [indicator_of_notMem hω]
        simp only; linarith [(hN1 ω).2]
  have hGM : ∫ ω, G ω * (1 - M ω) ∂P ≤ M0 * P.real A := by
    rw [← integral_indicator_one hAm, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω =>
      mul_nonneg (hG0 ω) (by linarith [(hM1 ω).2])) ((corb_int (C := 1)
      (measurable_one.indicator hAm) fun ω => ?_).const_mul M0) (Eventually.of_forall fun ω => ?_)
    · by_cases hω : ω ∈ A <;> simp [hω]
    · by_cases hω : ω ∈ A
      · simp only [hG, indicator_of_mem hω, Pi.one_apply, mul_one]
        have h1 := hlow ω hω
        have h2 : 0 < 1 - M ω := hM0p.trans_le h1
        have e : (M0 / (1 - M ω)) ^ 2 * (1 - M ω) = M0 * (M0 / (1 - M ω)) := by field_simp
        rw [e]
        exact mul_le_of_le_one_right hM0p.le ((div_le_one h2).2 h1)
      · simp [hG, hω]
  set e₁ := Real.exp (-(1 / ρ ^ 5 * M0 / 2)) with he₁
  have hi1 : Integrable (fun ω => 16 * (u s' y ω - N ω) ^ 2) P := by
    refine (corb_int (G := fun ω => (u s' y ω - N ω) ^ 2) (C := 1)
      (((corb_m h s' y).sub hNm).pow_const 2) fun ω => ?_).const_mul 16
    rw [abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one, abs_le]
    constructor <;> linarith [(hN1 ω).1, (hN1 ω).2, (h.mem s' y ω).1, (h.mem s' y ω).2]
  have hi2 : Integrable (fun ω => e₁ * A.indicator 1 ω) P := by
    refine (corb_int (C := 1) (measurable_one.indicator hAm) fun ω => ?_).const_mul e₁
    by_cases hω : ω ∈ A <;> simp [hω]
  have hi3 : Integrable (fun ω => 4 / M0 ^ 2 * (G ω * (Y ω - M ω) ^ 2)) P := by
    refine (corb_int (G := fun ω => G ω * (Y ω - M ω) ^ 2) (C := 1)
      (hGm.mul ((hYm.sub hMm).pow_const 2)) fun ω => ?_).const_mul _
    rw [abs_of_nonneg (mul_nonneg (hG0 ω) (sq_nonneg _))]
    refine corb_mul_le (hG1 ω) (sq_nonneg _) ?_
    rw [sq_le_one_iff_abs_le_one, abs_le]
    constructor <;> linarith [(hM1 ω).1, (hM1 ω).2, (hY1 ω).1, (hY1 ω).2]
  have hpt : ∀ ω, Set.indicator {ω | u s' y ω < 1 / 2} (fun ω => Real.exp (-XX u t x s' ω)) ω ≤
      16 * (u s' y ω - N ω) ^ 2 + e₁ * A.indicator 1 ω +
        4 / M0 ^ 2 * (G ω * (Y ω - M ω) ^ 2) := fun ω => by
    have p1 : 0 ≤ 16 * (u s' y ω - N ω) ^ 2 := by positivity
    have p2 : 0 ≤ e₁ * A.indicator 1 ω :=
      mul_nonneg (Real.exp_pos _).le (indicator_nonneg (fun _ _ => zero_le_one) ω)
    have p3 : 0 ≤ 4 / M0 ^ 2 * (G ω * (Y ω - M ω) ^ 2) :=
      mul_nonneg (by positivity) (mul_nonneg (hG0 ω) (sq_nonneg _))
    by_cases hu : u s' y ω < 1 / 2
    · rw [indicator_of_mem (show ω ∈ {ω | u s' y ω < 1 / 2} from hu), corb_XX h s' hr ht]
      have hYp : 0 ≤ 1 - Y ω := by linarith [(hY1 ω).2]
      have hKY := mul_le_mul_of_nonneg_right (corb_K hr) hYp
      rw [hsr] at hKY
      by_cases hω : ω ∈ A
      · have h1 := corb_pt (K := 1 / ρ ^ 5) (by positivity) hM0p (hlow ω hω) hYp
        have h2 := Real.exp_le_exp.2 (neg_le_neg hKY)
        rw [indicator_of_mem hω, hG, indicator_of_mem hω]
        rw [show 1 - Y ω - (1 - M ω) = -(Y ω - M ω) by ring, neg_sq] at h1
        simp only [Pi.one_apply, mul_one]
        linarith
      · have h1 : 1 - N ω < 1 / 4 := not_le.1 hω
        have h2 : Real.exp (-(14 * √(2 * Real.pi * (2 * ρ ^ 10)) / ρ ^ 10 * (1 - Y ω))) ≤ 1 :=
          Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity) hYp))
        have h3 : 1 ≤ 16 * (u s' y ω - N ω) ^ 2 := by nlinarith
        linarith
    · rw [indicator_of_notMem (show ω ∉ {ω | u s' y ω < 1 / 2} from hu)]
      linarith
  have hsum := integral_mono_of_nonneg (μ := P) (Eventually.of_forall fun ω =>
    indicator_nonneg (fun _ _ => (Real.exp_pos _).le) ω) ((hi1.add hi2).add hi3)
    (Eventually.of_forall hpt)
  simp only [Pi.add_apply] at hsum
  rw [integral_add (f := fun ω => 16 * (u s' y ω - N ω) ^ 2 + e₁ * A.indicator 1 ω)
    (hi1.add hi2) hi3, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_indicator_one hAm] at hsum
  have hP0 : 0 ≤ P.real A := measureReal_nonneg
  have he1 : e₁ ≤ 8 / l ^ 3 * ρ ^ 6 * Real.exp (27 / 64 * z) := by
    have hw : 0 < l / ρ ^ 2 * Real.exp (-(9 / 64 * z)) := by positivity
    have h1 := corb_exp_le hw
    have e2 : (l / ρ ^ 2 * Real.exp (-(9 / 64 * z))) ^ 2 / 2 = 1 / ρ ^ 5 * M0 / 2 := by
      rw [hM0, mul_pow, ← Real.exp_nat_mul,
        show ((2 : ℕ):ℝ) * -(9 / 64 * z) = -(9 / 32 * z) by push_cast; ring]
      field_simp
    have e3 : (l / ρ ^ 2 * Real.exp (-(9 / 64 * z))) ^ 3 =
        l ^ 3 / ρ ^ 6 * (Real.exp (27 / 64 * z))⁻¹ := by
      rw [mul_pow, ← Real.exp_nat_mul,
        show ((3 : ℕ):ℝ) * -(9 / 64 * z) = -(27 / 64 * z) by push_cast; ring, Real.exp_neg]
      field_simp
    rw [e2, e3] at h1
    refine h1.trans (le_of_eq ?_)
    have := Real.exp_pos (27 / 64 * z)
    field_simp
  have t2 : e₁ * P.real A ≤ 8 / l ^ 3 * ρ ^ 6 * Real.exp (27 / 64 * z) * (4 * ε) :=
    mul_le_mul he1 hPA hP0 (by positivity)
  have t3 : 4 / M0 ^ 2 * ∫ ω, G ω * (Y ω - M ω) ^ 2 ∂P ≤
      16 / l ^ 2 * ε * ρ ^ 6 * Real.exp (27 / 64 * z) := by
    calc _ ≤ 4 / M0 ^ 2 * (ρ ^ 12 / ρ ^ 5 * (M0 * (4 * ε))) := by
          refine mul_le_mul_of_nonneg_left (hE2.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left
            (hGM.trans (mul_le_mul_of_nonneg_left hPA hM0p.le)) (by positivity)
      _ = 16 / l ^ 2 * ε * ρ ^ 6 * Real.exp (9 / 32 * z) := by
          rw [hM0, Real.exp_neg]
          have := Real.exp_pos (9 / 32 * z)
          field_simp
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  have t1 : 16 * ∫ ω, (u s' y ω - N ω) ^ 2 ∂P ≤ 32 * ε * ρ ^ 6 * Real.exp (27 / 64 * z) := by
    have h1 : 32 * ε * ρ ^ 6 * 1 ≤ 32 * ε * ρ ^ 6 * Real.exp (27 / 64 * z) :=
      mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (by positivity)
    linarith
  calc _ ≤ _ := hsum
    _ ≤ _ := add_le_add (add_le_add t1 t2) t3
    _ = _ := by ring
end

private theorem corb : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (u : ℝ≥0 → ℝ → Ω → ℝ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    Sol (fun _ => 0) (fun _ => 1 - ε) P F u → ∀ (t x s : ℝ), 0 < t → t ≤ 1 → t / 2 ≤ s → s < t →
      ∫ y, ww (t - s) (x - y) ^ 2 *
        ∫ ω, Set.indicator {ω | u s.toNNReal y ω < 1 / 2} (fun ω => Real.exp (-XX u t x s ω)) ω ∂P ≤
      C * ε * (t - s) ^ (-(9 / 10) : ℝ) := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 / 4 * Real.exp (-18) := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; positivity
  set D := 32 + 32 / l ^ 3 + 16 / l ^ 2 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨196 * D * √(64 * Real.pi / 5), by positivity, ?_⟩
  intro Ω mΩ P F u ε hε _ h t x s ht0 ht1 hs1 hs2
  have hr : 0 < t - s := by linarith
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ 10 = t - s :=
    ⟨(t - s) ^ ((1 : ℝ) / 10), Real.rpow_pos_of_pos hr _, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num⟩
  have hρ1 : ρ ≤ 1 := by
    by_contra hc
    have := one_lt_pow₀ (not_le.1 hc) (n := 10) (by norm_num)
    linarith
  have h12 : ρ ^ 12 ≤ ρ ^ 10 := pow_le_pow_of_le_one hρ.le hρ1 (by norm_num)
  have hs0 : 0 < s := by linarith
  have hp12 : 0 < ρ ^ 12 := by positivity
  obtain ⟨S, hS⟩ : ∃ S : ℝ≥0, (S : ℝ) = s := ⟨⟨s, hs0.le⟩, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S : ℝ≥0, (S : ℝ) = s - ρ ^ 12 := ⟨⟨s - ρ ^ 12, by linarith⟩, rfl⟩
  have hpow : (t - s) ^ (-(9 / 10) : ℝ) = 1 / ρ ^ 9 := by
    rw [← hρr, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le, one_div, ← Real.rpow_natCast,
      ← Real.rpow_neg hρ.le]
    norm_num
  have hI : ∀ y, ∫ ω, Set.indicator {ω | u S y ω < 1 / 2} (fun ω => Real.exp (-XX u t x S ω)) ω ∂P ≤
      D * ε * ρ ^ 6 * Real.exp (27 / 64 * ((x - y) ^ 2 / ρ ^ 10)) := fun y =>
    corb_ptw hε.le h (s := S') (s' := S) (by rw [← NNReal.coe_pos, hS]; exact hs0)
      (by rw [← NNReal.coe_le_coe, hS, hS']; linarith) hρ hρ1 (by rw [hS, hS']; ring)
      (by rw [hS, hρr]) x y hl
  rw [hpow, ← hS, Real.toNNReal_coe, hS, ← hρr]
  rw [hS] at hI
  have hb : 0 < 5 / (64 * ρ ^ 10) := by positivity
  have hgi := ((integrable_exp_neg_mul_sq hb).comp_sub_left x).const_mul (196 * D * ε / ρ ^ 14)
  have hgv : ∫ y, 196 * D * ε / ρ ^ 14 * Real.exp (-(5 / (64 * ρ ^ 10)) * (x - y) ^ 2) =
      196 * D * √(64 * Real.pi / 5) * ε * (1 / ρ ^ 9) := by
    rw [integral_const_mul, integral_sub_left_eq_self
      (fun y => Real.exp (-(5 / (64 * ρ ^ 10)) * y ^ 2)) volume x, integral_gaussian,
      show Real.pi / (5 / (64 * ρ ^ 10)) = 64 * Real.pi / 5 * ρ ^ (2 * 5) by field_simp,
      Real.sqrt_mul (by positivity), corb_sqrt_even hρ 5]
    field_simp
  rw [← hgv]
  refine integral_mono_of_nonneg (Eventually.of_forall fun y => mul_nonneg (sq_nonneg _)
    (integral_nonneg fun ω => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) ω)) hgi
    (Eventually.of_forall fun y => ?_)
  refine (mul_le_mul_of_nonneg_left (hI y) (sq_nonneg _)).trans (le_of_eq ?_)
  have e1 : ww (ρ ^ 10) (x - y) ^ 2 = 196 / ρ ^ 20 * Real.exp (-((x - y) ^ 2 / (2 * ρ ^ 10))) := by
    rw [ww, mul_pow, ← Real.exp_nat_mul]
    congr 1
    · field_simp; norm_num
    · congr 1; push_cast
      rw [show -(x - y) ^ 2 / (4 * ρ ^ 10) = -((x - y) ^ 2 / (4 * ρ ^ 10)) by ring]
      field_simp
      ring
  have e2 : Real.exp (-(5 / (64 * ρ ^ 10)) * (x - y) ^ 2) =
      Real.exp (-((x - y) ^ 2 / (2 * ρ ^ 10))) * Real.exp (27 / 64 * ((x - y) ^ 2 / ρ ^ 10)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  simp only [e1, e2]
  field_simp

/-! ### Moments determine the law -/

/-- monomial of the field along a list of space-time points -/
private noncomputable def law_mon {Ω : Type*} (u : ℝ≥0 → ℝ → Ω → ℝ) (l : List (ℝ≥0 × ℝ)) (ω : Ω) :
    ℝ := (l.map (fun q => u q.1 q.2 ω)).prod

private lemma law_mon_mem {Ω : Type*} {u : ℝ≥0 → ℝ → Ω → ℝ} (hm : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1)
    (l : List (ℝ≥0 × ℝ)) (ω : Ω) : law_mon u l ω ∈ Icc (0 : ℝ) 1 := by
  induction l with
  | nil => simp [law_mon]
  | cons q l ih =>
    have h := hm q.1 q.2 ω
    simp only [law_mon, List.map_cons, List.prod_cons] at ih ⊢
    exact ⟨mul_nonneg h.1 ih.1, (mul_le_of_le_one_left ih.1 h.2).trans ih.2⟩

private lemma law_mon_abs {Ω : Type*} {u : ℝ≥0 → ℝ → Ω → ℝ} (hm : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1)
    (l : List (ℝ≥0 × ℝ)) (ω : Ω) : |law_mon u l ω| ≤ 1 := by
  have h := law_mon_mem hm l ω
  rw [abs_of_nonneg h.1]
  exact h.2

private lemma law_mon_meas {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {u : ℝ≥0 → ℝ → Ω → ℝ} (ha : ∀ t x, Measurable[F t] (u t x)) (l : List (ℝ≥0 × ℝ)) (s : ℝ≥0)
    (hs : ∀ q ∈ l, q.1 ≤ s) : Measurable[F s] (law_mon u l) := by
  induction l with
  | nil => exact measurable_const
  | cons q l ih =>
    have h1 : Measurable[F s] (u q.1 q.2) := (ha q.1 q.2).mono (F.mono (hs q (by simp))) le_rfl
    have h2 := ih (fun p hp => hs p (by simp [hp]))
    have h3 : law_mon u (q :: l) = fun ω => u q.1 q.2 ω * law_mon u l ω := by
      ext ω
      simp [law_mon]
    rw [h3]
    exact Measurable.mul h1 h2

private lemma law_mom_cons {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u : ℝ≥0 → ℝ → Ω → ℝ)
    (q : ℝ≥0 × ℝ) (l : List (ℝ≥0 × ℝ)) (L : Multiset ℝ) :
    mom P (law_mon u (q :: l)) u q.1 L = mom P (law_mon u l) u q.1 (q.2 ::ₘ L) := by
  unfold mom
  congr 1
  ext ω
  simp only [law_mon, List.map_cons, List.prod_cons, Multiset.map_cons, Multiset.prod_cons]
  ring

private lemma law_mom_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : ℝ → ℝ}
    [IsProbabilityMeasure P] {u : ℝ≥0 → ℝ → Ω → ℝ} (hi : ∀ x, ∀ᵐ ω ∂P, u 0 x ω = f x)
    (L : Multiset ℝ) : mom P (law_mon u []) u 0 L = (L.map f).prod := by
  have h : ∀ᵐ ω ∂P, (L.map (fun x => u 0 x ω)).prod = (L.map f).prod := by
    induction L using Multiset.induction_on with
    | empty => simp
    | cons a L ih =>
      filter_upwards [ih, hi a] with ω h1 h2
      simp [h1, h2]
  have h' : mom P (law_mon u []) u 0 L = ∫ _ω, (L.map f).prod ∂P := by
    unfold mom
    refine integral_congr_ae ?_
    filter_upwards [h] with ω hω
    simp [law_mon, hω]
  rw [h']
  simp

section
variable {Ω₁ Ω₂ : Type*} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂] {f : ℝ → ℝ}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {F₁ : Filtration ℝ≥0 m₁} {F₂ : Filtration ℝ≥0 m₂}
    {u₁ : ℝ≥0 → ℝ → Ω₁ → ℝ} {u₂ : ℝ≥0 → ℝ → Ω₂ → ℝ} {B : ℝ → ℝ}

private lemma law_sorted (h₁ : Sol B f P₁ F₁ u₁) (h₂ : Sol B f P₂ F₂ u₂)
    (huni : ∀ (s : ℝ≥0) (G₁ : Ω₁ → ℝ) (G₂ : Ω₂ → ℝ), Measurable[F₁ s] G₁ → Measurable[F₂ s] G₂ →
      (∀ ω, |G₁ ω| ≤ 1) → (∀ ω, |G₂ ω| ≤ 1) → (∀ L, mom P₁ G₁ u₁ s L = mom P₂ G₂ u₂ s L) →
      ∀ (r : ℝ≥0) (L : Multiset ℝ), mom P₁ G₁ u₁ (s + r) L = mom P₂ G₂ u₂ (s + r) L)
    (l : List (ℝ≥0 × ℝ)) (hl : l.Pairwise (fun a b => b.1 ≤ a.1)) :
    ∀ s : ℝ≥0, (∀ q ∈ l, q.1 ≤ s) → ∀ L : Multiset ℝ,
      mom P₁ (law_mon u₁ l) u₁ s L = mom P₂ (law_mon u₂ l) u₂ s L := by
  have := h₁.prob
  have := h₂.prob
  induction l with
  | nil =>
    intro s _ L
    have h := huni 0 (law_mon u₁ []) (law_mon u₂ []) measurable_const measurable_const
      (law_mon_abs h₁.mem []) (law_mon_abs h₂.mem [])
      (fun L => by rw [law_mom_zero h₁.init, law_mom_zero h₂.init]) s L
    rwa [zero_add] at h
  | cons q l ih =>
    intro s hs L
    rw [List.pairwise_cons] at hl
    have hq : ∀ p ∈ q :: l, p.1 ≤ q.1 := by
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact le_rfl
      · exact hl.1 p hp
    have h := huni q.1 (law_mon u₁ (q :: l)) (law_mon u₂ (q :: l))
      (law_mon_meas h₁.adapted _ _ hq) (law_mon_meas h₂.adapted _ _ hq)
      (law_mon_abs h₁.mem _) (law_mon_abs h₂.mem _)
      (fun L => by rw [law_mom_cons, law_mom_cons, ih hl.2 q.1 hl.1]) (s - q.1) L
    rwa [add_tsub_cancel_of_le (hs q (by simp))] at h

private lemma law_moments (h₁ : Sol B f P₁ F₁ u₁) (h₂ : Sol B f P₂ F₂ u₂)
    (huni : ∀ (s : ℝ≥0) (G₁ : Ω₁ → ℝ) (G₂ : Ω₂ → ℝ), Measurable[F₁ s] G₁ → Measurable[F₂ s] G₂ →
      (∀ ω, |G₁ ω| ≤ 1) → (∀ ω, |G₂ ω| ≤ 1) → (∀ L, mom P₁ G₁ u₁ s L = mom P₂ G₂ u₂ s L) →
      ∀ (r : ℝ≥0) (L : Multiset ℝ), mom P₁ G₁ u₁ (s + r) L = mom P₂ G₂ u₂ (s + r) L)
    (l : List (ℝ≥0 × ℝ)) : ∫ ω, law_mon u₁ l ω ∂P₁ = ∫ ω, law_mon u₂ l ω ∂P₂ := by
  let R : ℝ≥0 × ℝ → ℝ≥0 × ℝ → Prop := fun a b => b.1 ≤ a.1
  have : Std.Total R := ⟨fun a b => le_total b.1 a.1⟩
  have : IsTrans _ R := ⟨fun a b c hab hbc => le_trans (α := ℝ≥0) hbc hab⟩
  have : DecidableRel R := Classical.decRel _
  have hp : (l.insertionSort R).Perm l := List.perm_insertionSort R l
  have hs : (l.insertionSort R).Pairwise R := List.pairwise_insertionSort R l
  have e₁ : law_mon u₁ l = law_mon u₁ (l.insertionSort R) := by
    ext ω
    exact ((hp.map _).prod_eq).symm
  have e₂ : law_mon u₂ l = law_mon u₂ (l.insertionSort R) := by
    ext ω
    exact ((hp.map _).prod_eq).symm
  rw [e₁, e₂]
  obtain ⟨s, hs'⟩ : ∃ s : ℝ≥0, ∀ q ∈ l.insertionSort R, q.1 ≤ s := by
    refine ⟨((l.insertionSort R).map Prod.fst).sum, fun q hq => ?_⟩
    exact List.le_sum_of_mem (List.mem_map_of_mem hq)
  have h := law_sorted h₁ h₂ huni _ hs s hs' 0
  simpa [mom] using h
end

/-- the path space -/
private abbrev LawE := C(ℝ≥0, C(ℝ, Set.Icc (0 : ℝ) 1))

private theorem path_meas {Ω : Type*} [mΩ : MeasurableSpace Ω] {u : ℝ≥0 → ℝ → Ω → ℝ}
    (hu : ∀ t x, Measurable (u t x)) (hc : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => u p.1 p.2 ω)
    (hm : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1) :
    @Measurable _ _ mΩ (borel C(ℝ≥0, C(ℝ, Set.Icc (0 : ℝ) 1))) (solutionPath u hc hm) := by
  change Measurable (solutionPath u hc hm)
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  rw [ContinuousMap.measurable_iff_eval]
  intro x
  exact (hu t x).subtype_mk

private lemma law_polish : PolishSpace LawE := by
  have h : CompleteSpace LawE := inferInstance
  have h' : TopologicalSpace.IsCompletelyMetrizableSpace LawE :=
    ⟨UniformSpace.metricSpace LawE, rfl, h⟩
  constructor

/-- evaluation at a space-time point as a bounded continuous function -/
private noncomputable def law_ev (q : ℝ≥0 × ℝ) : BoundedContinuousFunction LawE ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun γ => ((γ q.1 q.2 : Set.Icc (0 : ℝ) 1) : ℝ))
    (by fun_prop) 1 (fun γ => by
      have h := (γ q.1 q.2).2
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2)

private lemma law_closure {g : BoundedContinuousFunction LawE ℝ}
    (hg : g ∈ Submonoid.closure (range law_ev)) :
    ∃ l : List (ℝ≥0 × ℝ), ∀ γ, g γ = (l.map (fun q => law_ev q γ)).prod := by
  induction hg using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨q, rfl⟩ := hg
    exact ⟨[q], by simp⟩
  | one => exact ⟨[], by simp⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨l, hl⟩ := iha
    obtain ⟨l', hl'⟩ := ihb
    exact ⟨l ++ l', fun γ => by simp [hl, hl']⟩

private lemma law_ext {μ ν : Measure LawE} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ l : List (ℝ≥0 × ℝ), ∫ γ, (l.map (fun q => law_ev q γ)).prod ∂μ =
      ∫ γ, (l.map (fun q => law_ev q γ)).prod ∂ν) : μ = ν := by
  have := law_polish
  let A0 : Subalgebra ℝ (BoundedContinuousFunction LawE ℝ) := Algebra.adjoin ℝ (range law_ev)
  let A : StarSubalgebra ℝ (BoundedContinuousFunction LawE ℝ) :=
    { A0 with
      star_mem' := by
        intro a ha
        have : star a = a := by
          ext x
          simp
        rw [this]
        exact ha }
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (𝕜 := ℝ) (A := A) ?_ ?_
  · intro γ γ' hne
    obtain ⟨t, x, htx⟩ : ∃ t x, γ t x ≠ γ' t x := by
      by_contra hcon
      push Not at hcon
      exact hne (by ext t x; rw [hcon t x])
    refine ⟨_, ⟨(law_ev (t, x)).toContinuousMap, ⟨law_ev (t, x), ?_, rfl⟩, rfl⟩, ?_⟩
    · exact Algebra.subset_adjoin (mem_range_self _)
    · exact fun e => htx (Subtype.ext e)
  · intro g hg
    have hg' : g ∈ Submodule.span ℝ (Submonoid.closure (range law_ev) : Set _) := by
      rw [← Algebra.adjoin_eq_span]
      exact hg
    clear hg
    induction hg' using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨l, hl⟩ := law_closure hg
      simp_rw [hl]
      exact h l
    | zero => simp
    | add a b _ _ iha ihb =>
      simp only [FunLike.coe_add, Pi.add_apply]
      rw [integral_add (a.integrable μ) (b.integrable μ), iha, ihb,
        integral_add (a.integrable ν) (b.integrable ν)]
    | smul c a _ iha =>
      simp only [FunLike.coe_smul, Pi.smul_apply]
      rw [integral_smul, integral_smul, iha]

private theorem law_eq {Ω₁ Ω₂ : Type*} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂] {f : ℝ →
    ℝ}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {F₁ : Filtration ℝ≥0 m₁} {F₂ : Filtration ℝ≥0 m₂}
    {u₁ : ℝ≥0 → ℝ → Ω₁ → ℝ} {u₂ : ℝ≥0 → ℝ → Ω₂ → ℝ} {B : ℝ → ℝ} (h₁ : Sol B f P₁ F₁ u₁)
    (h₂ : Sol B f P₂ F₂ u₂)
    (huni : ∀ (s : ℝ≥0) (G₁ : Ω₁ → ℝ) (G₂ : Ω₂ → ℝ), Measurable[F₁ s] G₁ → Measurable[F₂ s] G₂ →
      (∀ ω, |G₁ ω| ≤ 1) → (∀ ω, |G₂ ω| ≤ 1) → (∀ L, mom P₁ G₁ u₁ s L = mom P₂ G₂ u₂ s L) →
      ∀ (r : ℝ≥0) (L : Multiset ℝ), mom P₁ G₁ u₁ (s + r) L = mom P₂ G₂ u₂ (s + r) L)
    (hc₁ : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => u₁ p.1 p.2 ω)
    (hm₁ : ∀ t x ω, u₁ t x ω ∈ Icc (0 : ℝ) 1)
    (hc₂ : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => u₂ p.1 p.2 ω)
    (hm₂ : ∀ t x ω, u₂ t x ω ∈ Icc (0 : ℝ) 1) :
    solutionLaw P₁ u₁ hc₁ hm₁ = solutionLaw P₂ u₂ hc₂ hm₂ := by
  have := h₁.prob
  have := h₂.prob
  have k₁ : Measurable (solutionPath u₁ hc₁ hm₁) :=
    path_meas (fun t x => (h₁.adapted t x).mono (F₁.le t) le_rfl) hc₁ hm₁
  have k₂ : Measurable (solutionPath u₂ hc₂ hm₂) :=
    path_meas (fun t x => (h₂.adapted t x).mono (F₂.le t) le_rfl) hc₂ hm₂
  change P₁.map (solutionPath u₁ hc₁ hm₁) = P₂.map (solutionPath u₂ hc₂ hm₂)
  have : IsFiniteMeasure (P₁.map (solutionPath u₁ hc₁ hm₁)) := inferInstance
  have : IsFiniteMeasure (P₂.map (solutionPath u₂ hc₂ hm₂)) := inferInstance
  refine law_ext fun l => ?_
  have hmeas : Measurable fun γ : LawE => (l.map (fun q => law_ev q γ)).prod := by
    refine Continuous.measurable ?_
    exact continuous_list_prod _ fun q _ => (law_ev q).continuous
  rw [integral_map k₁.aemeasurable hmeas.aestronglyMeasurable,
    integral_map k₂.aemeasurable hmeas.aestronglyMeasurable]
  exact law_moments h₁ h₂ huni l

/-! ### Coming down from infinity -/

private theorem mild_iff {b : ℕ → ℝ} {binf : ℝ} {f : ℝ → ℝ} (S : WFSPDESolution) :
    IsMildSolution b binf f S ↔ @Mild S.Ω S.mΩ (drift b binf) f S.P S.F S.W S.u := by
  let := S.mΩ
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, -, h8⟩
    exact ⟨h1, h2, fun t x => (@measurable_pi_iff _ _ _ (S.F t) _ _).1 (h3 t) x, h4, h5, h6, h8⟩
  · intro h
    exact ⟨h.prob, h.wn, fun t => (@measurable_pi_iff _ _ _ (S.F t) _ _).2
      fun x => h.adapted t x, h.cont, h.mem, h.init,
      fun hc hm => path_meas (fun t x => (h.adapted t x).mono (S.F.le t) le_rfl) hc hm, h.eq⟩

section Tr
variable {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'} {F : Filtration ℝ≥0 mΩ} {W : Set (ℝ × ℝ) → Ω → ℝ} {u : ℝ≥0 → ℝ → Ω → ℝ}

/-- pulled back filtration -/
private def fin_F (F : Filtration ℝ≥0 mΩ) (e : Ω' ≃ᵐ Ω) : Filtration ℝ≥0 mΩ' where
  seq t := (F t).comap e
  mono' _ _ h := MeasurableSpace.comap_mono (F.mono h)
  le' t := (MeasurableSpace.comap_mono (F.le t)).trans e.measurable.comap_le

private lemma fin_meas (e : Ω' ≃ᵐ Ω) (t : ℝ≥0) : Measurable[fin_F F e t, F t] e :=
  comap_measurable _

private lemma fin_wn (e : Ω' ≃ᵐ Ω) (he : MeasurePreserving e P' P) (h : IsWhiteNoise F P W) :
    IsWhiteNoise (fin_F F e) P' (fun A => W A ∘ e) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun A hA => (h1 A hA).comp e.measurable, ⟨fun I => ⟨?_, ?_⟩⟩,
    fun A hA => (h3 A hA).comp_measurePreserving he, fun A hA => ?_, fun A B hA hB => ⟨?_, ?_⟩,
    fun t A hA hs => ?_, fun t A hA hs => ?_⟩
  · exact (h2.hasGaussianLaw I).aemeasurable.comp_quasiMeasurePreserving he.quasiMeasurePreserving
  · have h0 := (h2.hasGaussianLaw I).isGaussian_map
    rw [← he.map_eq, AEMeasurable.map_map_of_aemeasurable
      (by rw [he.map_eq]; exact (h2.hasGaussianLaw I).aemeasurable) e.measurable.aemeasurable] at h0
    exact h0
  · rw [← h4 A hA]
    exact he.integral_comp' (fun ω => W A ω)
  · exact (he.integrable_comp_emb e.measurableEmbedding).2 (h5 A B hA hB).1
  · rw [← (h5 A B hA hB).2]
    exact he.integral_comp' (fun ω => W A ω * W B ω)
  · exact (h6 t A hA hs).comp_measurable (fin_meas e t)
  · rw [Indep_iff]
    rintro _ _ ⟨s, hs', rfl⟩ ⟨v, hv, rfl⟩
    have := (Indep_iff _ _ _).1 (h7 t A hA hs) (W A ⁻¹' s) v ⟨s, hs', rfl⟩ hv
    rw [← he.measure_preimage_equiv, ← he.measure_preimage_equiv,
      ← he.measure_preimage_equiv] at this
    exact this

private def fin_E (e : Ω' ≃ᵐ Ω) (E : WalshElementary F) : WalshElementary (fin_F F e) where
  n := E.n
  start := E.start
  stop := E.stop
  le := E.le
  spatial := E.spatial
  spatialMeas := E.spatialMeas
  spatialFin := E.spatialFin
  coeff j := E.coeff j ∘ e
  coeffMeas j := (E.coeffMeas j).comp_measurable (fin_meas e _)
  coeffBdd j := (E.coeffBdd j).imp fun _ h ω => h (e ω)

private lemma fin_walsh (e : Ω' ≃ᵐ Ω) (he : MeasurePreserving e P' P) {H : ℝ × ℝ → Ω → ℝ}
    {Z : Ω → ℝ} (h : IsWalshIntegral F P W H Z) :
    IsWalshIntegral (fin_F F e) P' (fun A => W A ∘ e) (fun p => H p ∘ e) (Z ∘ e) := by
  obtain ⟨E, h1, h2⟩ := h
  refine ⟨fun n => fin_E e (E n), h1.congr fun n => ?_, h2.congr fun n => ?_⟩
  · exact (he.lintegral_map_equiv (fun ω => ∫⁻ p,
      ENNReal.ofReal (((E n).toProcess p ω - H p ω) ^ 2) ∂volume) e)
  · exact (he.lintegral_map_equiv (fun ω =>
      ENNReal.ofReal (((E n).integral W ω - Z ω) ^ 2)) e)

private lemma fin_mild (e : Ω' ≃ᵐ Ω) (he : MeasurePreserving e P' P) {B f : ℝ → ℝ}
    (h : Mild B f P F W u) :
    Mild B f P' (fin_F F e) (fun A => W A ∘ e) (fun t x => u t x ∘ e) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hw := fin_wn e he h2
  refine ⟨⟨?_⟩, hw, fun t x => (h3 t x).comp (fin_meas e t), fun ω => h4 (e ω),
    fun t x ω => h5 t x (e ω), fun x => he.quasiMeasurePreserving.ae (h6 x), fun t x ht => ?_⟩
  · rw [← preimage_univ (f := e), he.measure_preimage_equiv, measure_univ]
  · obtain ⟨Z, h1, h2⟩ := h7 t x ht
    have hq := fin_walsh (H := noiseIntegrand u t x) e he h1
    exact ⟨Z ∘ e, hq, he.quasiMeasurePreserving.ae h2⟩
end Tr

/-- universe lift -/
private theorem mild_lift {b : ℕ → ℝ} {binf : ℝ} {f : ℝ → ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {W : Set (ℝ × ℝ) → Ω → ℝ} {u : ℝ≥0 → ℝ → Ω → ℝ}
    (h : Mild (drift b binf) f P F W u) : ∃ S : WFSPDESolution, IsMildSolution b binf f S := by
  let e : ULift Ω ≃ᵐ Ω := MeasurableEquiv.ulift
  have he : MeasurePreserving e (P.map e.symm) P :=
    ⟨e.measurable, by rw [Measure.map_map e.measurable e.symm.measurable]; simp⟩
  exact ⟨⟨_, _, _, _, _, _⟩, (mild_iff _).2 (fin_mild e he h)⟩

section Core
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {u : ℝ≥0 → ℝ → Ω → ℝ} {ε : ℝ}

private noncomputable def fin_c (r : ℝ) : ℝ := 14 / r * Real.sqrt (2 * Real.pi * (2 * r))

private lemma fin_c_eq {r : ℝ} (hr : 0 < r) : fin_c r = 28 * Real.sqrt Real.pi / Real.sqrt r := by
  have h : 2 * Real.pi * (2 * r) = 2 ^ 2 * (Real.pi * r) := by ring
  have h2 : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
  have h3 : Real.sqrt r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  rw [fin_c, h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
    Real.sqrt_mul Real.pi_pos.le, div_mul_eq_mul_div, div_eq_div_iff hr.ne' h3]
  linear_combination (28 * Real.sqrt Real.pi) * h2

private lemma fin_c_pos {r : ℝ} (hr : 0 < r) : 0 < fin_c r := by
  rw [fin_c]; have := Real.pi_pos; positivity

private lemma fin_c_tendsto : Tendsto fin_c (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun r : ℝ => (Real.sqrt r)⁻¹) (𝓝[>] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with r hr using Real.sqrt_pos.2 hr
  have h2 : Tendsto (fun r : ℝ => 28 * Real.sqrt Real.pi * (Real.sqrt r)⁻¹) (𝓝[>] 0) atTop :=
    h1.const_mul_atTop (by have := Real.pi_pos; positivity)
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [fin_c_eq hr, div_eq_mul_inv]

private lemma fin_ww {r : ℝ} (hr : 0 < r) (y : ℝ) : ww r y = fin_c r * heatKernel (2 * r) y := by
  have h3 : Real.sqrt (2 * Real.pi * (2 * r)) ≠ 0 :=
    (Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)).ne'
  rw [ww, fin_c, heatKernel, ite_eq_right (by positivity), show 2 * (2 * r) = 4 * r by ring]
  field_simp

private lemma fin_slice (hc : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => u p.1 p.2 ω) (s : ℝ≥0) (ω : Ω) :
    Continuous fun y => u s y ω := (hc ω).comp (Continuous.prodMk_right s)

private lemma fin_XX (hc : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => u p.1 p.2 ω)
    (hm : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1) {t s : ℝ} (hs : s < t) (x : ℝ) (ω : Ω) :
    XX u t x s ω = fin_c (t - s) * (1 - ha (2 * (t - s)) (fun y => u s.toNNReal y ω) x) := by
  have hr : 0 < t - s := sub_pos.2 hs
  have hu : Continuous fun y => u s.toNNReal y ω := fin_slice hc _ ω
  have h2 : (0 : ℝ) < 2 * (t - s) := by positivity
  have hi : Integrable fun y => heatKernel (2 * (t - s)) (x - y) * u s.toNNReal y ω := by
    refine (hk_integrable (2 * (t - s)) x).mul_bdd (c := 1) hu.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hm s.toNNReal y ω).1], (hm s.toNNReal y ω).2⟩
  have h3 := integral_sub (hk_integrable (2 * (t - s)) x) hi
  rw [hk_integral h2] at h3
  rw [XX, ha, ite_eq_right h2.ne', ← h3, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [fin_ww hr]
  ring

private lemma fin_ha_meas (hu : ∀ t x, Measurable (u t x))
    (hc : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => u p.1 p.2 ω) (r x : ℝ) (s : ℝ≥0) :
    Measurable fun ω => ha r (fun y => u s y ω) x := by
  unfold ha
  split_ifs
  · exact hu s x
  · have h1 : Measurable fun p : Ω × ℝ => heatKernel r (x - p.2) * u s p.2 p.1 :=
      ((hk_cont r).measurable.comp (measurable_const.sub measurable_snd)).mul
        ((field_meas hu hc).comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))
    exact (h1.stronglyMeasurable.integral_prod_right').measurable

private lemma fin_ha_int (h : Sol (fun _ => 0) (fun _ => 1 - ε) P F u) {r : ℝ} (hr : 0 ≤ r)
    (s : ℝ≥0) (x : ℝ) : Integrable (fun ω => ha r (fun y => u s y ω) x) P := by
  have := h.prob
  have hu : ∀ t x, Measurable (u t x) := fun t x => (h.adapted t x).mono (F.le t) le_rfl
  refine Integrable.of_bound (C := 1) (fin_ha_meas hu h.cont r x s).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  have := ha_mem hr (g := fun y => u s y ω) (fin_slice h.cont _ ω).measurable
    (fun y => h.mem s y ω) x
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [this.1], this.2⟩

private lemma fin_mean (h : Sol (fun _ => 0) (fun _ => 1 - ε) P F u) {r : ℝ} (hr : 0 ≤ r) (s : ℝ≥0)
    (hs : 0 < (s : ℝ)) (x : ℝ) : ∫ ω, ha r (fun y => u s y ω) x ∂P = 1 - ε := by
  have := h.prob
  have hu : ∀ t x, Measurable (u t x) := fun t x => (h.adapted t x).mono (F.le t) le_rfl
  have hint : ∀ {r : ℝ}, 0 ≤ r → ∀ s, Integrable (fun ω => ha r (fun y => u s y ω) x) P :=
    fun hr s => fin_ha_int h hr s x
  have h1 := h.R1 (s + r) x 0 s (by positivity) zero_le (by linarith) (fun _ => 1)
    measurable_const (by simp)
  have e : (s : ℝ) + r - s = r := by ring
  simp only [one_mul, integral_zero, mul_zero, intervalIntegral.integral_zero, e,
    NNReal.coe_zero, sub_zero] at h1
  rw [integral_sub (hint hr s) (hint (by positivity) 0), sub_eq_zero] at h1
  rw [h1]
  have h2 : ∀ᵐ ω ∂P, ∀ q : ℚ, u 0 q ω = 1 - ε := ae_all_iff.2 fun q => h.init q
  have h3 : ∀ᵐ ω ∂P, ha (s + r) (fun y => u 0 y ω) x = 1 - ε := by
    filter_upwards [h2] with ω hω
    have h4 : (fun y => u 0 y ω) = fun _ => 1 - ε :=
      Continuous.ext_on Rat.denseRange_cast (fin_slice h.cont _ ω) continuous_const
        (by rintro _ ⟨q, rfl⟩; exact hω q)
    have h5 : (0 : ℝ) < s + r := by positivity
    rw [h4, ha, ite_eq_right h5.ne', integral_mul_const, hk_integral h5, one_mul]
  rw [integral_congr_ae h3]
  simp

private lemma fin_path (hc : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => u p.1 p.2 ω)
    (hm : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1) (t : ℝ≥0) (x : ℝ) (ω : Ω) {s : ℕ → ℝ}
    (h0 : ∀ n, 0 ≤ s n) (hs : ∀ n, s n < t) (hl : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => ha (2 * (t - s n)) (fun y => u (s n).toNNReal y ω) x) atTop
      (𝓝 (u t x ω)) := by
  have h1 := ha_field_cont (g := fun s y => u (s / 2) y ω)
    ((hc ω).comp ((continuous_fst.div_const 2).prodMk continuous_snd))
    (fun s y => hm _ y ω) (2 * t) x
  have h2 := h1 (2 * t) (by simp)
  have h3 : Tendsto (fun n => 2 * (s n).toNNReal) atTop
      (𝓝[{s : ℝ≥0 | (s : ℝ) ≤ 2 * t}] (2 * t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (continuous_real_toNNReal.tendsto (t : ℝ)).comp hl
      rw [Real.toNNReal_coe] at this
      exact this.const_mul 2
    · simp only [mem_ofPred_eq, NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (h0 n)]
      linarith [hs n]
  have h4 := h2.tendsto.comp h3
  have e : ∀ a : ℝ≥0, 2 * a / 2 = a := fun a => by
    rw [mul_comm]; exact mul_div_cancel_right₀ a two_ne_zero
  simp only [Function.comp_def, e, NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (h0 _),
    sub_self] at h4
  rw [ha, ite_eq_left rfl] at h4
  exact h4.congr fun n => by rw [mul_sub]

private lemma fin_rpow {t s C : ℝ} (hC : 0 ≤ C) (h1 : t / 2 ≤ s) (h2 : s < t) (ht : t ≤ 1) :
    IntervalIntegrable (fun r => C * (t - r) ^ (-(9 / 10) : ℝ)) volume (t / 2) s ∧
    ∫ r in (t / 2)..s, C * (t - r) ^ (-(9 / 10) : ℝ) ≤ 10 * C := by
  have h3 : ContinuousOn (fun r => C * (t - r) ^ (-(9 / 10) : ℝ)) (uIcc (t / 2) s) := by
    refine continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun r hr => Or.inl ?_)
    rw [uIcc_of_le h1] at hr
    linarith [hr.2]
  refine ⟨h3.intervalIntegrable, ?_⟩
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun z => z ^ (-(9 / 10) : ℝ)) t,
    integral_rpow (Or.inl (by norm_num))]
  have h5 : (t - t / 2) ^ (-(9 / 10) + 1 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
  have h6 : 0 ≤ (t - s) ^ (-(9 / 10) + 1 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h7 : ((t - t / 2) ^ (-(9 / 10) + 1 : ℝ) - (t - s) ^ (-(9 / 10) + 1 : ℝ)) /
      (-(9 / 10) + 1 : ℝ) ≤ 10 := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  nlinarith

private lemma fin_Y_meas (h : Sol (fun _ => 0) (fun _ => 1 - ε) P F u) {t s : ℝ} (hs : s < t)
    (x : ℝ) :
    Measurable (fun ω => Real.exp (-XX u t x s ω)) := by
  have hu : ∀ t x, Measurable (u t x) := fun t x => (h.adapted t x).mono (F.le t) le_rfl
  simp only [fin_XX h.cont h.mem hs]
  exact ((measurable_const.mul (measurable_const.sub (fin_ha_meas hu h.cont _ x _))).neg).exp

private lemma fin_XX_nonneg (h : Sol (fun _ => 0) (fun _ => 1 - ε) P F u) {t s : ℝ} (hs : s < t)
    (x : ℝ) (ω : Ω) : 0 ≤ XX u t x s ω := by
  rw [fin_XX h.cont h.mem hs]
  have := ha_mem (r := 2 * (t - s)) (by linarith) (g := fun y => u s.toNNReal y ω)
    (fin_slice h.cont _ ω).measurable (fun y => h.mem _ y ω) x
  exact mul_nonneg (fin_c_pos (sub_pos.2 hs)).le (by linarith [this.2])

private lemma fin_start (h : Sol (fun _ => 0) (fun _ => 1 - ε) P F u) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    1 - fin_c (t / 2) * ε ≤ ∫ ω, Real.exp (-XX u t x (t / 2) ω) ∂P := by
  have := h.prob
  have hs : t / 2 < t := by linarith
  have hu : ∀ t x, Measurable (u t x) := fun t x => (h.adapted t x).mono (F.le t) le_rfl
  have hr : 0 ≤ 2 * (t - t / 2) := by linarith
  have hi := fin_ha_int h hr (t / 2).toNNReal x
  have hX : Integrable (fun ω => 1 - XX u t x (t / 2) ω) P := by
    simp only [fin_XX h.cont h.mem hs]
    exact (integrable_const _).sub (((integrable_const _).sub hi).const_mul _)
  have hE : ∫ ω, (1 - XX u t x (t / 2) ω) ∂P = 1 - fin_c (t / 2) * ε := by
    simp only [fin_XX h.cont h.mem hs]
    have hi' := ((integrable_const (μ := P) (1 : ℝ)).sub hi).const_mul (fin_c (t - t / 2))
    simp only [Pi.sub_apply] at hi'
    rw [integral_sub (integrable_const _) hi',
      integral_const_mul, integral_sub (integrable_const _) hi, fin_mean h hr _ (by simpa using ht)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [show t - t / 2 = t / 2 by ring]; ring
  rw [← hE]
  refine integral_mono hX ?_ fun ω => ?_
  · refine Integrable.of_bound (C := 1) (fin_Y_meas h hs x).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (fin_XX_nonneg h hs x ω))
  · have := Real.add_one_le_exp (-XX u t x (t / 2) ω)
    simp only; linarith

private lemma fin_low {C : ℝ} (hC0 : 0 ≤ C) (hε : 0 < ε)
    (h : Sol (fun _ => 0) (fun _ => 1 - ε) P F u) {t s : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (h1 : t / 2 ≤ s) (h2 : s < t) (x : ℝ)
    (hC : ∀ s, t / 2 ≤ s → s < t → ∫ y, ww (t - s) (x - y) ^ 2 *
        ∫ ω, Set.indicator {ω | u s.toNNReal y ω < 1 / 2} (fun ω => Real.exp (-XX u t x s ω)) ω ∂P ≤
      C * ε * (t - s) ^ (-(9 / 10) : ℝ)) :
    1 - fin_c (t / 2) * ε - 5 * (C * ε) ≤ ∫ ω, Real.exp (-XX u t x s ω) ∂P := by
  have h3 := cora h t x (t / 2) s (by linarith) h1 h2
  have h4 := fin_start h ht x
  obtain ⟨h5, h6⟩ := fin_rpow (C := C * ε) (by positivity) h1 h2 ht1
  suffices hh : ∫ r in (t / 2)..s, ∫ y, ww (t - r) (x - y) ^ 2 *
        ∫ ω, Set.indicator {ω | u r.toNNReal y ω < 1 / 2} (fun ω => Real.exp (-XX u t x r ω)) ω ∂P ≤
      10 * (C * ε) by linarith
  by_cases hi : IntervalIntegrable (fun r => ∫ y, ww (t - r) (x - y) ^ 2 *
        ∫ ω, Set.indicator {ω | u r.toNNReal y ω < 1 / 2} (fun ω => Real.exp (-XX u t x r ω)) ω ∂P)
        volume (t / 2) s
  · exact (intervalIntegral.integral_mono_on h1 hi h5 fun r hr =>
      hC r hr.1 (hr.2.trans_lt h2)).trans h6
  · rw [intervalIntegral.integral_undef hi]
    positivity

private lemma fin_end (h : Sol (fun _ => 0) (fun _ => 1 - ε) P F u) (t : ℝ≥0) (ht : 0 < (t : ℝ))
    (x K : ℝ) (hK : ∀ s : ℝ, t / 2 ≤ s → s < t → 1 - K ≤ ∫ ω, Real.exp (-XX u t x s ω) ∂P) :
    P.real {ω | u t x ω < 1} ≤ K := by
  have := h.prob
  have hu : ∀ t x, Measurable (u t x) := fun t x => (h.adapted t x).mono (F.le t) le_rfl
  have hS : MeasurableSet {ω | u t x ω < 1} := measurableSet_lt (hu t x) measurable_const
  let s : ℕ → ℝ := fun n => t - t / 2 * (1 / ((n : ℝ) + 1))
  have hn : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := fun n =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have hs1 : ∀ n, (t : ℝ) / 2 ≤ s n := fun n => by
    simp only [s]; nlinarith [(hn n).2]
  have hs2 : ∀ n, s n < t := fun n => by
    simp only [s]; nlinarith [mul_pos (half_pos ht) (hn n).1]
  have hs3 : Tendsto s atTop (𝓝 t) := by
    simpa [s] using (tendsto_const_nhds (x := (t : ℝ))).sub
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((t : ℝ) / 2))
  have hY : ∀ n ω, Real.exp (-XX u t x (s n) ω) ≤ 1 := fun n ω =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (fin_XX_nonneg h (hs2 n) x ω))
  have hYi : ∀ n, Integrable (fun ω => Real.exp (-XX u t x (s n) ω)) P := fun n =>
    Integrable.of_bound (C := 1) (fin_Y_meas h (hs2 n) x).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hY n ω)
  have hlim : Tendsto (fun n => ∫ ω, Set.indicator {ω | u t x ω < 1}
      (fun ω => Real.exp (-XX u t x (s n) ω)) ω ∂P) atTop (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((fin_Y_meas h (hs2 n) x).indicator hS).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hY n ω
    · by_cases hω : u t x ω < 1
      · simp only [indicator_of_mem (show ω ∈ {ω | u t x ω < 1} from hω)]
        refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
        simp only [fin_XX h.cont h.mem (hs2 _)]
        have h1 : Tendsto (fun n => fin_c (t - s n)) atTop atTop := by
          refine fin_c_tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
          · simpa using (tendsto_const_nhds (x := (t : ℝ))).sub hs3
          · exact Eventually.of_forall fun n => sub_pos.2 (hs2 n)
        exact h1.atTop_mul_pos (sub_pos.2 hω) (tendsto_const_nhds.sub
          (fin_path h.cont h.mem t x ω (fun n => by linarith [hs1 n]) hs2 hs3))
      · simp only [indicator_of_notMem (show ω ∉ {ω | u t x ω < 1} from hω)]
        exact tendsto_const_nhds
  rw [integral_zero] at hlim
  have hlim' := hlim.add_const K
  rw [zero_add] at hlim'
  refine ge_of_tendsto' hlim' fun n => ?_
  have h1 := hK (s n) (hs1 n) (hs2 n)
  have h2 : ∫ ω, Real.exp (-XX u t x (s n) ω) ∂P ≤ ∫ ω, (Set.indicator {ω | u t x ω < 1}
      (fun ω => Real.exp (-XX u t x (s n) ω)) ω +
        Set.indicator {ω | u t x ω < 1}ᶜ (fun _ => 1) ω) ∂P := by
    refine integral_mono (hYi n) (((hYi n).indicator hS).add
      ((integrable_const (1 : ℝ)).indicator hS.compl)) fun ω => ?_
    by_cases hω : ω ∈ {ω | u t x ω < 1}
    · simp [hω]
    · have := hY n ω
      simpa [hω] using this
  rw [integral_add ((hYi n).indicator hS) ((integrable_const (1 : ℝ)).indicator hS.compl),
    integral_indicator hS.compl, setIntegral_const, smul_eq_mul, mul_one,
    probReal_compl_eq_one_sub hS] at h2
  linarith
end Core

private theorem core : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (u : ℝ≥0 → ℝ → Ω → ℝ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    Sol (fun _ => 0) (fun _ => 1 - ε) P F u → ∀ (t : ℝ≥0) (x : ℝ), 0 < (t : ℝ) → (t : ℝ) ≤ 1 →
      P.real {ω | u t x ω < 1} ≤ C * ε / Real.sqrt t := by
  obtain ⟨C, hC0, hC⟩ := corb
  refine ⟨28 * Real.sqrt Real.pi / Real.sqrt (1 / 2) + 5 * C, by positivity,
    fun Ω mΩ P F u ε hε hε1 h t x ht ht1 => ?_⟩
  refine (fin_end h t ht x (fin_c (t / 2) * ε + 5 * (C * ε)) fun s hs1 hs2 => ?_).trans ?_
  · have := fin_low hC0 hε h ht ht1 hs1 hs2 x
      (fun s h1 h2 => hC Ω mΩ P F u ε hε hε1 h t x s ht ht1 h1 h2)
    linarith
  · have h1 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
    have h2 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.2 ht1
    have h3 : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.2 (by norm_num)
    rw [fin_c_eq (by positivity), show (t : ℝ) / 2 = 1 / 2 * t by ring, Real.sqrt_mul (by norm_num),
      le_div_iff₀ h1]
    have h4 : 28 * Real.sqrt Real.pi / (Real.sqrt (1 / 2) * Real.sqrt t) * Real.sqrt t =
      28 * Real.sqrt Real.pi / Real.sqrt (1 / 2) := by field_simp
    have h5 : 5 * (C * ε) * Real.sqrt t ≤ 5 * (C * ε) := mul_le_of_le_one_right (by positivity) h2
    calc _ = (28 * Real.sqrt Real.pi / (Real.sqrt (1 / 2) * Real.sqrt t) * Real.sqrt t) * ε +
        5 * (C * ε) * Real.sqrt t := by ring
      _ ≤ _ := by rw [h4]; linarith

/-! ### Large powers of a solution -/

section
variable {n : ℕ}
private def gap_Nice (φ : ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  (Measurable fun p : ℝ × (Fin n → ℝ) => φ p.1 p.2) ∧ ∃ C, 0 ≤ C ∧ ∀ s w, |φ s w| ≤ C
private noncomputable def gap_Col (t : ℝ) (x : Fin n → ℝ) (i j : Fin n)
    (φ : ℝ → (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, PP (t - s) (fun w => heatKernel (t - s) (x j - w i) * φ s w) x
private noncomputable def gap_Src (t : ℝ) (x : Fin n → ℝ) (φ : ℝ → (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, PP (t - s) (φ s) x
private def gap_VN (V : ℝ → Multiset ℝ → ℝ) : Prop :=
  (∀ n : ℕ, Measurable fun p : ℝ × (Fin n → ℝ) => V p.1 (cf p.2)) ∧
    ∃ K, 0 ≤ K ∧ ∀ s L, |V s L| ≤ K * (L.card + 1)
private lemma gap_congr {t : ℝ} (ht : 0 ≤ t) {f g : ℝ → ℝ} (h : ∀ s, 0 < s → s < t → f s = g s) :
    ∫ s in (0 : ℝ)..t, f s = ∫ s in (0 : ℝ)..t, g s := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) t)] with s hs h'
  rw [uIoc_of_le ht] at h'
  exact h s h'.1 (lt_of_le_of_ne h'.2 fun e => hs (by simp [e]))
private lemma gap_nice_lin {φ ψ : ℝ → (Fin n → ℝ) → ℝ} (hφ : gap_Nice φ) (hψ : gap_Nice ψ) (c : ℝ) :
    gap_Nice (fun s w => φ s w + c * ψ s w) := by
  obtain ⟨h1, C, hC, h2⟩ := hφ
  obtain ⟨h3, D, hD, h4⟩ := hψ
  refine ⟨h1.add (h3.const_mul c), C + |c| * D, by positivity, fun s w => ?_⟩
  refine (abs_add_le _ _).trans (add_le_add (h2 s w) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h4 s w) (abs_nonneg c)
private lemma gap_PP_lin {r : ℝ} (hr : 0 < r) {φ ψ : (Fin n → ℝ) → ℝ} (hφ : Measurable φ)
    (hψ : Measurable ψ) {C D : ℝ} (hC : ∀ w, |φ w| ≤ C) (hD : ∀ w, |ψ w| ≤ D) (c : ℝ)
    (x : Fin n → ℝ) : PP r (fun w => φ w + c * ψ w) x = PP r φ x + c * PP r ψ x := by
  unfold PP
  rw [← integral_const_mul, ← integral_add (PP_integrable hr hφ hC x)
    ((PP_integrable hr hψ hD x).const_mul c)]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only
  ring
private lemma gap_Src_lin {φ ψ : ℝ → (Fin n → ℝ) → ℝ} (hφ : gap_Nice φ) (hψ : gap_Nice ψ) (c : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (x : Fin n → ℝ) :
    gap_Src t x (fun s w => φ s w + c * ψ s w) = gap_Src t x φ + c * gap_Src t x ψ := by
  obtain ⟨h1, C, hC, h2⟩ := hφ
  obtain ⟨h3, D, hD, h4⟩ := hψ
  unfold gap_Src
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    (PP_src_intble h1 h2 t ht x) ((PP_src_intble h3 h4 t ht x).const_mul c)]
  refine gap_congr ht fun s hs hst => ?_
  exact gap_PP_lin (sub_pos.2 hst) (h1.comp measurable_prodMk_left)
    (h3.comp measurable_prodMk_left) (h2 s) (h4 s) c x
private lemma gap_hk_meas (r a : ℝ) (i : Fin n) :
    Measurable fun w : Fin n → ℝ => heatKernel r (a - w i) :=
  (hk_cont r).measurable.comp (measurable_const.sub (measurable_pi_apply i))
private lemma gap_hk_bd {r : ℝ} (hr : 0 < r) (y : ℝ) {a C : ℝ} (h : |a| ≤ C) :
    |heatKernel r y * a| ≤ 1 / Real.sqrt r * C := by
  rw [abs_mul, abs_of_nonneg (hk_nonneg r y)]
  exact mul_le_mul (hk_le_one_div_sqrt hr y) h (abs_nonneg _) (by positivity)
private lemma gap_Col_lin {φ ψ : ℝ → (Fin n → ℝ) → ℝ} (hφ : gap_Nice φ) (hψ : gap_Nice ψ) (c : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (x : Fin n → ℝ) (i j : Fin n) :
    gap_Col t x i j (fun s w => φ s w + c * ψ s w) =
      gap_Col t x i j φ + c * gap_Col t x i j ψ := by
  obtain ⟨h1, C, hC, h2⟩ := hφ
  obtain ⟨h3, D, hD, h4⟩ := hψ
  unfold gap_Col
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    (PP_col_intble h1 h2 t ht x i j) ((PP_col_intble h3 h4 t ht x i j).const_mul c)]
  refine gap_congr ht fun s hs hst => ?_
  have hr := sub_pos.2 hst
  have e := gap_PP_lin hr (φ := fun w => heatKernel (t - s) (x j - w i) * φ s w)
    (ψ := fun w => heatKernel (t - s) (x j - w i) * ψ s w)
    ((gap_hk_meas _ _ i).mul (h1.comp measurable_prodMk_left))
    ((gap_hk_meas _ _ i).mul (h3.comp measurable_prodMk_left))
    (fun w => gap_hk_bd hr _ (h2 s w)) (fun w => gap_hk_bd hr _ (h4 s w)) c x
  rw [← e]
  congr 1
  ext w
  ring
private lemma gap_emb (S : Finset (Fin n)) (w : Fin n → ℝ) :
    cf (w ∘ S.orderEmbOfFin rfl) = S.val.map w := by
  have h : Finset.univ.map (S.orderEmbOfFin rfl).toEmbedding = S := by
    simp
  have h' := congrArg (fun T : Finset (Fin n) => T.val.map w) h
  rw [← h']
  simp only [Finset.map_val, Multiset.map_map]
  rfl
private lemma gap_split (p : Fin n → Prop) [DecidablePred p] (g : Fin n → ℝ → ℝ)
    (hg : ∀ i, ∫ y, g i y = 1) (Φ : (Subtype p → ℝ) → ℝ) :
    ∫ w : Fin n → ℝ, (∏ i, g i (w i)) * Φ (fun i => w i) =
      ∫ y : Subtype p → ℝ, (∏ i : Subtype p, g i (y i)) * Φ y := by
  let A : (Subtype p → ℝ) → ℝ := fun y => (∏ i : Subtype p, g i (y i)) * Φ y
  let D : ({i // ¬ p i} → ℝ) → ℝ := fun y => ∏ i : {i // ¬ p i}, g i (y i)
  have hD : ∫ y, D y = 1 := by
    have h := integral_fintype_prod_volume_eq_prod (fun (i : {i // ¬ p i}) (y : ℝ) => g i y)
    simp only [hg, Finset.prod_const_one] at h
    exact h
  have e := (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n => ℝ) p).integral_comp'
    (fun q : (Subtype p → ℝ) × ({i // ¬ p i} → ℝ) => A q.1 * D q.2)
  have e2 : ∫ q : (Subtype p → ℝ) × ({i // ¬ p i} → ℝ), A q.1 * D q.2 =
    (∫ y, A y) * ∫ y, D y := integral_prod_mul A D
  rw [e2, hD, mul_one] at e
  rw [← e]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only
  rw [← Fintype.prod_subtype_mul_prod_subtype p]
  change _ = ((∏ i : Subtype p, g i (w i)) * Φ (fun i => w i)) * ∏ i : {i // ¬ p i}, g i (w i)
  ring
private lemma gap_reindex {m : ℕ} (p : Fin n → Prop) (e : Fin m ≃ Subtype p)
    (g : Fin n → ℝ → ℝ) (hg : ∀ i, ∫ y, g i y = 1) (Φ : (Subtype p → ℝ) → ℝ) :
    ∫ w : Fin n → ℝ, (∏ i, g i (w i)) * Φ (fun i => w i) =
      ∫ w : Fin m → ℝ, (∏ k, g (e k) (w k)) * Φ (fun i => w (e.symm i)) := by
  classical
  rw [gap_split p g hg Φ,
    ← (volume_measurePreserving_piCongrLeft (fun _ : Subtype p => ℝ) e).integral_comp']
  refine integral_congr_ae (.of_forall fun w => ?_)
  have hk : ∀ k, (MeasurableEquiv.piCongrLeft (fun _ : Subtype p => ℝ) e) w (e k) = w k :=
    fun k => Equiv.piCongrLeft_apply_apply (fun _ : Subtype p => ℝ) e w k
  simp only
  rw [← e.prod_comp]
  simp only [hk]
  congr 2
  ext i
  rw [← hk, e.apply_symm_apply]
/-- dummy coordinates integrate to one -/
private lemma gap_PP_emb {m : ℕ} {r : ℝ} (hr : 0 < r) (ι : Fin m → Fin n)
    (hι : Function.Injective ι) (ψ : (Fin m → ℝ) → ℝ) (x : Fin n → ℝ) :
    PP r ψ (x ∘ ι) = PP r (fun w => ψ (w ∘ ι)) x := by
  classical
  let e : Fin m ≃ Subtype (fun i => i ∈ Set.range ι) := Equiv.ofInjective ι hι
  have h1 := gap_reindex (fun i => i ∈ Set.range ι) e (fun i y => heatKernel r (x i - y))
    (fun i => hk_integral hr (x i)) (fun y => ψ (fun k => y ⟨ι k, k, rfl⟩))
  refine Eq.trans ?_ h1.symm
  refine integral_congr_ae (.of_forall fun w => ?_)
  have hk : (fun k => w (e.symm ⟨ι k, k, rfl⟩)) = w := by
    ext k
    exact congrArg w (e.symm_apply_apply k)
  simp only [hk]
  rfl
private lemma gap_comp_meas {m : ℕ} (ι : Fin m → Fin n) :
    Measurable fun w : Fin n → ℝ => w ∘ ι :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (ι i)
private lemma gap_upd_meas (i j : Fin n) :
    Measurable fun w : Fin n → ℝ => Function.update w j (w i) := by
  refine measurable_pi_iff.2 fun k => ?_
  by_cases h : k = j
  · subst h
    simpa using measurable_pi_apply i
  · simpa [Function.update_of_ne h] using measurable_pi_apply k
private lemma gap_VN.bd {V : ℝ → Multiset ℝ → ℝ} (hV : gap_VN V) (n : ℕ) : ∃ K, 0 ≤ K ∧
    ∀ s L, L.card ≤ n → |V s L| ≤ K := by
  obtain ⟨_, K, hK, h⟩ := hV
  refine ⟨K * (n + 1), by positivity, fun s L hL => (h s L).trans ?_⟩
  gcongr
private lemma gap_VN.nice {V : ℝ → Multiset ℝ → ℝ} (hV : gap_VN V) (S : Finset (Fin n)) :
    gap_Nice (fun s w => V s (S.val.map w)) := by
  obtain ⟨K, hK, h⟩ := hV.bd n
  refine ⟨?_, K, hK, fun s w => h s _ (by simpa using S.card_le_univ)⟩
  have := (hV.1 S.card).comp (measurable_fst.prodMk
    ((gap_comp_meas (S.orderEmbOfFin rfl)).comp measurable_snd))
  simpa only [Function.comp_def, ← gap_emb] using this
private lemma gap_VN.niceU {V : ℝ → Multiset ℝ → ℝ} (hV : gap_VN V) (S : Finset (Fin n))
    (i j : Fin n) : gap_Nice (fun s w => V s (S.val.map (Function.update w j (w i)))) := by
  obtain ⟨h1, K, hK, h⟩ := hV.nice S
  exact ⟨h1.comp (measurable_fst.prodMk ((gap_upd_meas i j).comp measurable_snd)), K, hK,
    fun s w => h s _⟩
private lemma gap_nice0 : gap_Nice (fun (_ : ℝ) (_ : Fin n → ℝ) => (0 : ℝ)) :=
  ⟨measurable_const, 0, le_rfl, by simp⟩
private lemma gap_sum {m : ℕ} (S : Finset (Fin n)) (ι : Fin m ↪o Fin n)
    (hι : Finset.univ.map ι.toEmbedding = S) (F : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j ∈ Finset.Ioi i, F (ι i) (ι j) =
      ∑ i, ∑ j ∈ Finset.Ioi i, if i ∈ S ∧ j ∈ S then F i j else 0 := by
  rw [← Finset.sum_subset (Finset.subset_univ S)
    (fun i _ hi => Finset.sum_eq_zero fun j _ => ite_eq_right (fun h => hi h.1))]
  subst hι
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (Finset.Ioi (ι i)).filter (· ∈ Finset.univ.map ι.toEmbedding) =
      (Finset.Ioi i).map ι.toEmbedding := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨h1, k', rfl⟩
      exact ⟨k', ι.lt_iff_lt.1 h1, rfl⟩
    · rintro ⟨k', h1, rfl⟩
      exact ⟨ι.lt_iff_lt.2 h1, k', rfl⟩
  have h2 : ∀ j, (ι.toEmbedding i ∈ Finset.univ.map ι.toEmbedding ∧
      j ∈ Finset.univ.map ι.toEmbedding) ↔ j ∈ Finset.univ.map ι.toEmbedding := fun j =>
    and_iff_right (Finset.mem_map_of_mem _ (Finset.mem_univ i))
  simp only [h2]
  rw [← Finset.sum_filter]
  change _ = ∑ a ∈ (Finset.Ioi (ι i)).filter (· ∈ Finset.univ.map ι.toEmbedding), F (ι i) a
  rw [h, Finset.sum_map]
  rfl
/-- the hierarchy of a sub-configuration, with dummy variables -/
private lemma gap_sub {V : ℝ → Multiset ℝ → ℝ} {g : ∀ n : ℕ, ℝ → (Fin n → ℝ) → ℝ}
    (h : Hier 1 V g) (S : Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    V t (S.val.map x) = PP t (fun w => V 0 (S.val.map w)) x +
      gap_Src t x (fun s w => g S.card s (w ∘ S.orderEmbOfFin rfl)) +
      ∑ i, ∑ j ∈ Finset.Ioi i, gap_Col t x i j (fun s w => if i ∈ S ∧ j ∈ S then
        V s ((S.erase j).val.map w) - V s (S.val.map (Function.update w j (w i))) else 0) := by
  have hmap : Finset.univ.map (S.orderEmbOfFin rfl).toEmbedding = S := by simp
  have hh := h S.card (x ∘ S.orderEmbOfFin rfl) t ht ht1
  rw [gap_emb] at hh
  rw [hh, gap_PP_emb ht _ (S.orderEmbOfFin rfl).injective]
  simp only [gap_emb]
  have hc : ∀ (i j : Fin n) (D : ℝ → (Fin n → ℝ) → ℝ), gap_Col t x i j
      (fun s w => if i ∈ S ∧ j ∈ S then D s w else 0) =
        if i ∈ S ∧ j ∈ S then gap_Col t x i j D else 0 := by
    intro i j D
    split_ifs
    · rfl
    · simp [gap_Col, PP]
  simp only [hc]
  rw [← gap_sum S (S.orderEmbOfFin rfl) hmap]
  congr 1
  · congr 1
    refine gap_congr ht.le fun s _ hst => ?_
    exact gap_PP_emb (sub_pos.2 hst) _ (S.orderEmbOfFin rfl).injective _ x
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine gap_congr ht.le fun s _ hst => ?_
    rw [gap_PP_emb (sub_pos.2 hst) _ (S.orderEmbOfFin rfl).injective]
    congr 1
    ext w
    have e1 : ce (w ∘ S.orderEmbOfFin rfl) j =
        (S.erase (S.orderEmbOfFin rfl j)).val.map w := by
      have h' : (Finset.univ.erase j).map (S.orderEmbOfFin rfl).toEmbedding =
          S.erase (S.orderEmbOfFin rfl j) := by
        rw [Finset.map_erase, hmap]; rfl
      rw [← h', Finset.map_val, Multiset.map_map]
      rfl
    have e2 : cf (Function.update (w ∘ S.orderEmbOfFin rfl) j ((w ∘ S.orderEmbOfFin rfl) i)) =
        S.val.map (Function.update w (S.orderEmbOfFin rfl j) (w (S.orderEmbOfFin rfl i))) := by
      rw [← gap_emb, Function.update_comp_eq_of_injective _ (S.orderEmbOfFin rfl).injective]
      rfl
    rw [e1, e2]
    rfl
private lemma gap_diff {V : ℝ → Multiset ℝ → ℝ} (hV : gap_VN V) (i j : Fin n) :
    gap_Nice (fun s w => V s (ce w j) - V s (cf (Function.update w j (w i)))) := by
  have := gap_nice_lin (hV.nice (Finset.univ.erase j)) (hV.niceU Finset.univ i j) (-1)
  simp only [neg_one_mul, ← sub_eq_add_neg] at this
  exact this
private lemma gap_hier_lin {V W : ℝ → Multiset ℝ → ℝ} {f g : ∀ n : ℕ, ℝ → (Fin n → ℝ) → ℝ}
    (hV : gap_VN V) (hW : gap_VN W) (hf : ∀ n, gap_Nice (f n)) (hg : ∀ n, gap_Nice (g n))
    (h1 : Hier 1 V f) (h2 : Hier 1 W g) (c : ℝ) :
    Hier 1 (fun s L => V s L + c * W s L) (fun n s w => f n s w + c * g n s w) := by
  intro n x t ht ht1
  have e1 := h1 n x t ht ht1
  have e2 := h2 n x t ht ht1
  obtain ⟨v1, C, hC, v2⟩ := hV.nice (Finset.univ : Finset (Fin n))
  obtain ⟨w1, D, hD, w2⟩ := hW.nice (Finset.univ : Finset (Fin n))
  have l0 := gap_PP_lin ht (φ := fun w => V 0 (cf w)) (ψ := fun w => W 0 (cf w))
    (v1.comp measurable_prodMk_left) (w1.comp measurable_prodMk_left) (v2 0) (w2 0) c x
  have l1 := gap_Src_lin (hf n) (hg n) c ht.le x
  have l2 : ∀ i j : Fin n, gap_Col t x i j (fun s w => (V s (ce w j) + c * W s (ce w j)) -
      (V s (cf (Function.update w j (w i))) + c * W s (cf (Function.update w j (w i))))) =
      gap_Col t x i j (fun s w => V s (ce w j) - V s (cf (Function.update w j (w i)))) +
      c * gap_Col t x i j (fun s w => W s (ce w j) - W s (cf (Function.update w j (w i)))) := by
    intro i j
    rw [← gap_Col_lin (gap_diff hV i j) (gap_diff hW i j) c ht.le]
    congr 1
    ext s w
    ring
  change _ = PP t (fun w => V 0 (cf w) + c * W 0 (cf w)) x +
    gap_Src t x (fun s w => f n s w + c * g n s w) + ∑ i, ∑ j ∈ Finset.Ioi i,
      gap_Col t x i j (fun s w => (V s (ce w j) + c * W s (ce w j)) -
      (V s (cf (Function.update w j (w i))) + c * W s (cf (Function.update w j (w i)))))
  simp only [l2, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [l0, l1, e1, e2]
  simp only [gap_Col, gap_Src]
  ring
private lemma gap_exists_list {l l' : List ℝ} (h : (l : Multiset ℝ) ≤ l') :
    ∃ (x : Fin (Multiset.card (l' : Multiset ℝ)) → ℝ)
      (S : Finset (Fin (Multiset.card (l' : Multiset ℝ)))), cf x = l' ∧ S.val.map x = l := by
  obtain ⟨l'', hp, hs⟩ := Multiset.coe_le.1 h
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.1 hs
  have e1 : (Finset.univ : Finset (Fin l'.length)).val.map l'.get = (l' : Multiset ℝ) := by
    rw [Fin.univ_val_map, List.ofFn_get]
  have e2 : (Finset.univ.map f.toEmbedding).val.map l'.get = (l : Multiset ℝ) := by
    rw [Finset.map_val, Multiset.map_map, ← Multiset.coe_eq_coe.2 hp]
    have : (l'.get ∘ f.toEmbedding) = l''.get := by
      ext k; exact (hf k).symm
    rw [this, Fin.univ_val_map, List.ofFn_get]
  exact ⟨l'.get, Finset.univ.map f.toEmbedding, e1, e2⟩
private lemma gap_exists {L L' : Multiset ℝ} (h : L ≤ L') : ∃ (x : Fin L'.card → ℝ)
    (S : Finset (Fin L'.card)), cf x = L' ∧ S.val.map x = L := by
  have := gap_exists_list (l := L.toList) (l' := L'.toList) (by simpa using h)
  rwa [Multiset.coe_toList, Multiset.coe_toList] at this
private lemma gap_abs {a b A D : ℝ} (h : |a| ≤ A) (h' : |b| ≤ D) : |a - b| ≤ A + D := by
  rw [abs_le] at *
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]
private lemma gap_step {V W : ℝ → Multiset ℝ → ℝ} {f g : ∀ n : ℕ, ℝ → (Fin n → ℝ) → ℝ}
    (hV : gap_VN V) (hW : gap_VN W) (hf : ∀ n, gap_Nice (f n)) (hg : ∀ n, gap_Nice (g n))
    (h1 : Hier 1 V f) (h2 : Hier 1 W g) (hf0 : ∀ n s w, 0 ≤ f n s w) (hg0 : ∀ n s w, g n s w ≤ 0)
    (h0 : ∀ L L', L ≤ L' → W 0 L ≤ V 0 L')
    (ih : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ L L' : Multiset ℝ, L'.card < n → L ≤ L' → W t L ≤ V t L')
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (x : Fin n → ℝ) (S : Finset (Fin n)) :
    W t (S.val.map x) ≤ V t (cf x) := by
  classical
  have hsub : ∀ (S T : Finset (Fin n)) (w : Fin n → ℝ), S ⊆ T → S.val.map w ≤ T.val.map w :=
    fun S T w h => Multiset.map_le_map (Finset.val_le_iff.2 h)
  obtain ⟨K1, hK1, b1⟩ := hV.bd n
  obtain ⟨K2, hK2, b2⟩ := hW.bd n
  obtain ⟨m3, K3, hK3, b3⟩ := hf n
  have hgι : gap_Nice (fun s (w : Fin n → ℝ) => g S.card s (w ∘ S.orderEmbOfFin rfl)) := by
    obtain ⟨m, K, hK, b⟩ := hg S.card
    exact ⟨m.comp (measurable_fst.prodMk ((gap_comp_meas _).comp measurable_snd)), K, hK,
      fun s w => b s _⟩
  obtain ⟨m4, K4, hK4, b4⟩ := hgι
  have hcT : ∀ (T : Finset (Fin n)) (w : Fin n → ℝ), (T.val.map w).card ≤ n := fun T w => by
    simpa using T.card_le_univ
  let D : Fin n → Fin n → ℝ → (Fin n → ℝ) → ℝ := fun i j s w =>
    if i ∈ S ∧ j ∈ S then W s ((S.erase j).val.map w)
      else W s (S.val.map (Function.update w j (w i)))
  have hDm : ∀ i j, gap_Nice (D i j) := by
    intro i j
    by_cases h : i ∈ S ∧ j ∈ S
    · simpa only [D, ite_eq_left h] using hW.nice (S.erase j)
    · simpa only [D, ite_eq_right h] using hW.niceU S i j
  have hDb : ∀ i j s w, |D i j s w| ≤ K2 := by
    intro i j s w
    simp only [D]
    split_ifs <;> exact b2 s _ (hcT _ _)
  have key := cmp (T := 1) (fun s w => V s (cf w) - W s (S.val.map w))
    (fun w => V 0 (cf w) - W 0 (S.val.map w))
    (fun s w => f n s w - g S.card s (w ∘ S.orderEmbOfFin rfl))
    (fun i j s w => if i < j then V s (ce w j) - D i j s w else 0) 0 le_rfl (K1 + K2 + (K3 + K4))
    ((hV.nice Finset.univ).1.sub (hW.nice S).1)
    (((hV.nice Finset.univ).1.sub (hW.nice S).1).comp measurable_prodMk_left) (m3.sub m4)
    (fun i j => by
      by_cases h : i < j
      · simp only [ite_eq_left h]
        exact (hV.nice (Finset.univ.erase j)).1.sub (hDm i j).1
      · simp only [ite_eq_right h]; exact measurable_const)
    (fun s w => (gap_abs (b1 s _ (hcT _ _)) (b2 s _ (hcT _ _))).trans (by linarith))
    (fun w => (gap_abs (b1 0 _ (hcT _ _)) (b2 0 _ (hcT _ _))).trans (by linarith))
    (fun s w => (gap_abs (b3 s _) (b4 s _)).trans (by linarith))
    (fun i j s w => by
      split_ifs
      · exact (gap_abs (b1 s _ (hcT _ _)) (hDb i j s w)).trans (by linarith)
      · rw [abs_zero]; positivity)
    (fun w => sub_nonneg.2 (h0 _ _ (hsub _ _ w (Finset.subset_univ S))))
    (fun s w _ _ => by linarith [hf0 n s w, hg0 S.card s (w ∘ S.orderEmbOfFin rfl)])
    (fun i j s w hij hs hs1 => by
      rw [ite_eq_left hij]
      have hlt : (ce w j).card < n := by
        rw [ce_card]; have := j.pos; omega
      refine sub_nonneg.2 ?_
      simp only [D]
      split_ifs with h
      · exact ih s hs hs1 _ _ hlt
          (hsub _ _ w (Finset.erase_subset_erase j (Finset.subset_univ S)))
      · refine ih s hs hs1 _ _ hlt ?_
        have e : ∀ T : Finset (Fin n), j ∉ T →
            T.val.map (Function.update w j (w i)) = T.val.map w := fun T hT =>
          Multiset.map_congr rfl fun k hk =>
            Function.update_of_ne (fun e' => hT (by rw [← e']; exact hk)) _ _
        by_cases hj : j ∈ S
        · have hi : i ∉ S := fun hi => h ⟨hi, hj⟩
          have e1 : S.val.map (Function.update w j (w i)) =
              (insert i (S.erase j)).val.map w := by
            rw [Finset.insert_val_of_notMem (fun h' => hi (Finset.mem_of_mem_erase h')),
              Multiset.map_cons, ← e _ (Finset.notMem_erase j S)]
            conv_lhs => rw [← Finset.insert_erase hj,
              Finset.insert_val_of_notMem (Finset.notMem_erase j S), Multiset.map_cons]
            simp
          rw [e1]
          refine hsub _ _ w fun k hk => Finset.mem_erase.2 ⟨?_, Finset.mem_univ k⟩
          rcases Finset.mem_insert.1 hk with rfl | hk
          · exact hij.ne
          · exact Finset.ne_of_mem_erase hk
        · rw [e S hj]
          exact hsub _ _ w fun k hk =>
            Finset.mem_erase.2 ⟨fun e => hj (by rw [← e]; exact hk), Finset.mem_univ k⟩)
    (fun i j s w c => by
      by_cases h : i < j
      · simp only [ite_eq_left h, ce_update, D, Function.update_idem, Function.update_of_ne h.ne]
        congr 2
        refine congrArg (W s) (Multiset.map_congr rfl fun k hk => ?_)
        exact Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
      · simp only [ite_eq_right h])
    (fun t x ht ht1 => by
      have e1 := h1 n x t ht ht1
      have e2 := gap_sub h2 S x t ht ht1
      have l0 := gap_PP_lin ht (φ := fun w => V 0 (cf w)) (ψ := fun w => W 0 (S.val.map w))
        ((hV.nice Finset.univ).1.comp measurable_prodMk_left)
        ((hW.nice S).1.comp measurable_prodMk_left) (fun w => b1 0 _ (hcT _ _))
        (fun w => b2 0 _ (hcT _ _)) (-1) x
      have l1 := gap_Src_lin (hf n) ⟨m4, K4, hK4, b4⟩ (-1) ht.le x
      have l2 : ∀ i, ∀ j ∈ Finset.Ioi i, gap_Col t x i j (fun s w =>
          (if i < j then V s (ce w j) - D i j s w else 0) -
          (V s (cf (Function.update w j (w i))) - W s (S.val.map (Function.update w j (w i))))) =
          gap_Col t x i j (fun s w => V s (ce w j) - V s (cf (Function.update w j (w i)))) +
          (-1) * gap_Col t x i j (fun s w => if i ∈ S ∧ j ∈ S then W s ((S.erase j).val.map w) -
            W s (S.val.map (Function.update w j (w i))) else 0) := by
        intro i j hij
        have hN : gap_Nice (fun s w => if i ∈ S ∧ j ∈ S then W s ((S.erase j).val.map w) -
            W s (S.val.map (Function.update w j (w i))) else 0) := by
          by_cases h : i ∈ S ∧ j ∈ S
          · have := gap_nice_lin (hW.nice (S.erase j)) (hW.niceU S i j) (-1)
            simpa only [ite_eq_left h, neg_one_mul, ← sub_eq_add_neg] using this
          · simpa only [ite_eq_right h] using gap_nice0
        rw [← gap_Col_lin (gap_diff hV i j) hN (-1) ht.le]
        congr 1
        ext s w
        simp only [ite_eq_left (Finset.mem_Ioi.1 hij), D]
        split_ifs <;> ring
      change _ = _ + _ + ∑ i, ∑ j ∈ Finset.Ioi i, gap_Col t x i j (fun s w =>
          (if i < j then V s (ce w j) - D i j s w else 0) -
          (V s (cf (Function.update w j (w i))) - W s (S.val.map (Function.update w j (w i)))))
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (l2 i)]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [neg_one_mul, ← sub_eq_add_neg] at l0 l1
      simp only [zero_mul, sub_zero]
      rw [l0, e1, e2]
      have l1' : (∫ s in (0 : ℝ)..t, PP (t - s) (fun w => f n s w -
          g S.card s (w ∘ S.orderEmbOfFin rfl)) x) = _ := l1
      rw [l1']
      simp only [gap_Col, gap_Src]
      ring) t x ht ht1
  linarith
private lemma gap_main {V W : ℝ → Multiset ℝ → ℝ} {f g : ∀ n : ℕ, ℝ → (Fin n → ℝ) → ℝ}
    (hV : gap_VN V) (hW : gap_VN W) (hf : ∀ n, gap_Nice (f n)) (hg : ∀ n, gap_Nice (g n))
    (h1 : Hier 1 V f) (h2 : Hier 1 W g) (hf0 : ∀ n s w, 0 ≤ f n s w) (hg0 : ∀ n s w, g n s w ≤ 0)
    (h0 : ∀ L L', L ≤ L' → W 0 L ≤ V 0 L') (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (L L' : Multiset ℝ)
    (hL : L ≤ L') : W t L ≤ V t L' := by
  induction hn : L'.card using Nat.strong_induction_on generalizing t L L' with
  | _ n ih =>
    obtain ⟨x, S, hx, hS⟩ := gap_exists hL
    have := gap_step hV hW hf hg h1 h2 hf0 hg0 h0 (n := L'.card)
      (fun t ht ht1 L M hM hLM => ih M.card (hn ▸ hM) t ht ht1 L M hLM rfl) t ht ht1 x S
    rwa [hx, hS] at this
private lemma gap_VN_lin {V W : ℝ → Multiset ℝ → ℝ} (hV : gap_VN V) (hW : gap_VN W) (c : ℝ) :
    gap_VN (fun s L => V s L + c * W s L) := by
  obtain ⟨h1, C, hC, h2⟩ := hV
  obtain ⟨h3, D, hD, h4⟩ := hW
  refine ⟨fun n => (h1 n).add ((h3 n).const_mul c), C + |c| * D, by positivity, fun s w => ?_⟩
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, add_mul, mul_assoc]
  exact add_le_add (h2 s w) (mul_le_mul_of_nonneg_left (h4 s w) (abs_nonneg c))
end
/-- integrated coalescent count -/
private noncomputable def gap_J (U : ℝ → Multiset ℝ → ℝ) (r : ℝ) (L : Multiset ℝ) : ℝ :=
  ∫ ρ in Ioc (0 : ℝ) 1, if ρ ≤ r then U ρ L else 0
private lemma gap_J_eq (U : ℝ → Multiset ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (L : Multiset ℝ) : gap_J U r L = ∫ ρ in (0 : ℝ)..r, U ρ L := by
  have h : (fun ρ => if ρ ≤ r then U ρ L else 0) = (Iic r).indicator fun ρ => U ρ L := by
    ext ρ; simp [indicator]
  rw [gap_J, h, setIntegral_indicator measurableSet_Iic, intervalIntegral.integral_of_le hr,
    Ioc_inter_Iic, min_eq_right hr1]
private lemma gap_UN {U : ℝ → Multiset ℝ → ℝ} {CU : ℝ} (hU : IsU U CU) : gap_VN U :=
  ⟨hU.meas, 1, zero_le_one, fun s L => by
    rw [abs_of_nonneg (hU.nonneg s L)]; linarith [hU.le_card s L]⟩
private lemma gap_JN {U : ℝ → Multiset ℝ → ℝ} {CU : ℝ} (hU : IsU U CU) : gap_VN (gap_J U) := by
  refine ⟨fun n => ?_, 1, zero_le_one, fun s L => ?_⟩
  · have hm : Measurable (Function.uncurry fun (p : ℝ × (Fin n → ℝ)) (ρ : ℝ) =>
        if ρ ≤ p.1 then U ρ (cf p.2) else 0) :=
      Measurable.ite (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
        ((hU.meas n).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
        measurable_const
    exact (hm.stronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable
  · have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) 1)
      (f := fun ρ => if ρ ≤ s then U ρ L else 0) (C := 1 * (L.card + 1)) (by simp) (fun ρ _ => by
        split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg (hU.nonneg ρ L)]; linarith [hU.le_card ρ L]
        · rw [norm_zero]; positivity)
    simpa [gap_J] using this
private lemma gap_U_int {U : ℝ → Multiset ℝ → ℝ} {CU : ℝ} (hU : IsU U CU) (r : ℝ) (L : Multiset ℝ) :
    IntervalIntegrable (fun ρ => U ρ L) volume 0 r := by
  obtain ⟨x, hx⟩ := exists_cf L
  have hm : Measurable fun ρ => U ρ L := by
    have := (hU.meas L.card).comp (measurable_prodMk_right (y := x))
    simpa only [Function.comp_def, hx] using this
  refine (intervalIntegrable_const (c := (L.card : ℝ))).mono_fun hm.aestronglyMeasurable
    (.of_forall fun ρ => ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (hU.nonneg ρ L)]
  rw [abs_of_nonneg (by positivity)]
  exact hU.le_card ρ L
private lemma gap_sqrt {t : ℝ} (M : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => M / Real.sqrt s) volume 0 t ∧
    ∫ s in (0 : ℝ)..t, M / Real.sqrt s = 2 * M * Real.sqrt t := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (r := -(1 / 2))
    (by norm_num)
  have e : ∀ s, 0 < s → M * s ^ (-(1 / 2) : ℝ) = M / Real.sqrt s := fun s hs => by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hs.le]
    exact (div_eq_mul_inv _ _).symm
  constructor
  · have h' := h.const_mul M
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at h' ⊢
    exact h'.congr_fun (fun s hs => e s hs.1) measurableSet_Ioc
  · rw [← gap_congr ht fun s hs _ => e s hs, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num)), Real.sqrt_eq_rpow]
    norm_num
    ring
/-- the two orders of time integration on a triangle -/
private lemma gap_tri {K : ℝ → ℝ → ℝ} (hK : Measurable (Function.uncurry K)) {M : ℝ}
    (hM : ∀ σ s, |K σ s| ≤ M / Real.sqrt σ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun ρ => ∫ s in (0 : ℝ)..ρ, K (ρ - s) s) volume 0 t ∧
    ∫ ρ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..ρ, K (ρ - s) s =
      ∫ s in (0 : ℝ)..t, ∫ ρ in (0 : ℝ)..s, K (t - s) ρ := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  let G : ℝ → ℝ → ℝ := fun ρ σ => if σ ≤ ρ then K σ (ρ - σ) else 0
  have hs : Integrable (fun σ => M / Real.sqrt σ) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 (gap_sqrt M ht).1
  have hGm : Measurable (Function.uncurry G) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (hK.comp (measurable_snd.prodMk (measurable_fst.sub measurable_snd))) measurable_const
  have hG : Integrable (Function.uncurry G) (μ.prod μ) := by
    refine ((integrable_const (1 : ℝ)).mul_prod hs).mono' hGm.aestronglyMeasurable
      (.of_forall fun p => ?_)
    simp only [Function.uncurry, G, one_mul, Real.norm_eq_abs]
    split_ifs
    · exact hM _ _
    · rw [abs_zero]; exact (abs_nonneg _).trans (hM p.2 0)
  have i1 : ∀ ρ, 0 < ρ → ρ < t → ∫ σ, G ρ σ ∂μ = ∫ s in (0 : ℝ)..ρ, K (ρ - s) s := by
    intro ρ hρ hρt
    have h : G ρ = (Iic ρ).indicator fun σ => K σ (ρ - σ) := by
      ext σ; simp [G, indicator]
    have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := ρ) (fun s => K (ρ - s) s) ρ
    simp only [sub_sub_cancel, sub_self, sub_zero] at h2
    rw [h, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hρt.le,
      ← intervalIntegral.integral_of_le hρ.le, h2]
  have i2 : ∀ σ, 0 < σ → σ < t → ∫ ρ, G ρ σ ∂μ = ∫ s in (0 : ℝ)..(t - σ), K σ s := by
    intro σ hσ hσt
    have h : (fun ρ => G ρ σ) = (Ici σ).indicator fun ρ => K σ (ρ - σ) := by
      ext ρ; simp [G, indicator]
    have h2 := intervalIntegral.integral_comp_sub_right (a := σ) (b := t) (fun s => K σ s) σ
    rw [sub_self] at h2
    have h3 : Ioc 0 t ∩ Ici σ = Icc σ t := by
      ext ρ; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hσ.trans_le h.1, h.2⟩, h.1⟩⟩
    rw [h, setIntegral_indicator measurableSet_Ici, h3, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hσt.le, h2]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
    have h : IntegrableOn (fun ρ => ∫ σ, G ρ σ ∂μ) (Ioc 0 t) := hG.integral_prod_left
    exact (h.mono_set Ioo_subset_Ioc_self).congr_fun (fun ρ hρ => i1 ρ hρ.1 hρ.2) measurableSet_Ioo
  · have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
      (fun σ => ∫ s in (0 : ℝ)..(t - σ), K σ s) t
    simp only [sub_sub_cancel, sub_self, sub_zero] at h2
    rw [h2, ← gap_congr ht i1, ← gap_congr ht i2, intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_of_le ht]
    exact integral_integral_swap hG
private lemma gap_fub {n : ℕ} {D : ℝ → (Fin n → ℝ) → ℝ} (hD : gap_Nice D) {σ s : ℝ} (hσ : 0 < σ)
    (hs : 0 ≤ s) (x : Fin n → ℝ) (i j : Fin n) :
    PP σ (fun w => heatKernel σ (x j - w i) * ∫ ρ in (0 : ℝ)..s, D ρ w) x =
      ∫ ρ in (0 : ℝ)..s, PP σ (fun w => heatKernel σ (x j - w i) * D ρ w) x := by
  obtain ⟨m, M, hM, b⟩ := hD
  have h1 := PP_integrable hσ (gap_hk_meas σ (x j) i) (C := 1 / Real.sqrt σ) (fun w => by
    rw [abs_of_nonneg (hk_nonneg _ _)]; exact hk_le_one_div_sqrt hσ _) x
  have h2 : Integrable (Function.uncurry fun (w : Fin n → ℝ) (ρ : ℝ) =>
      (∏ k, heatKernel σ (x k - w k)) * (heatKernel σ (x j - w i) * D ρ w))
      ((volume : Measure (Fin n → ℝ)).prod (volume.restrict (Ioc 0 s))) := by
    have h3 := h1.mul_prod (integrable_const (μ := volume.restrict (Ioc 0 s)) M)
    refine h3.mono ?_ (.of_forall fun p => ?_)
    · have h4 : Measurable fun p : (Fin n → ℝ) × ℝ =>
          (∏ k, heatKernel σ (x k - p.1 k)) * (heatKernel σ (x j - p.1 i) * D p.2 p.1) :=
        ((Finset.measurable_prod _ fun k _ => gap_hk_meas σ (x k) k).comp measurable_fst).mul
          (((gap_hk_meas σ (x j) i).comp measurable_fst).mul
            (m.comp (measurable_snd.prodMk measurable_fst)))
      exact h4.aestronglyMeasurable
    · simp only [Function.uncurry, norm_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa [abs_of_nonneg hM] using b p.2 p.1
  unfold PP
  rw [intervalIntegral.integral_of_le hs]
  rw [← integral_integral_swap h2]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only
  rw [intervalIntegral.integral_of_le hs, ← integral_const_mul, ← integral_const_mul]
private lemma gap_sum_int {n : ℕ} (S : Finset (Fin n)) {t : ℝ} {φ : Fin n → ℝ → ℝ}
    (h : ∀ j, IntervalIntegrable (φ j) volume 0 t) :
    IntervalIntegrable (fun ρ => ∑ j ∈ S, φ j ρ) volume 0 t := by
  have := IntervalIntegrable.sum S fun j _ => h j
  rwa [Finset.sum_fn] at this
private lemma gap_K {n : ℕ} {D : ℝ → (Fin n → ℝ) → ℝ} (hD : gap_Nice D) (x : Fin n → ℝ)
    (i j : Fin n) : Measurable (Function.uncurry fun σ s : ℝ =>
      PP σ (fun w => heatKernel σ (x j - w i) * D s w) x) ∧ ∃ M, ∀ σ s,
        |PP σ (fun w => heatKernel σ (x j - w i) * D s w) x| ≤ M / Real.sqrt σ := by
  obtain ⟨m, M, hM, b⟩ := hD
  constructor
  · have h : Measurable (Function.uncurry fun (p : ℝ × ℝ) (w : Fin n → ℝ) =>
        (∏ k, heatKernel p.1 (x k - w k)) * (heatKernel p.1 (x j - w i) * D p.2 w)) := by
      have h1 : ∀ (a : ℝ) (k : Fin n), Measurable fun q : (ℝ × ℝ) × (Fin n → ℝ) =>
          heatKernel q.1.1 (a - q.2 k) := fun a k =>
        hk_meas.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_const.sub ((measurable_pi_apply k).comp measurable_snd)))
      exact (Finset.measurable_prod _ fun k _ => h1 (x k) k).mul ((h1 (x j) i).mul
        (m.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    exact (h.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
  · refine ⟨M, fun σ s => ?_⟩
    rcases lt_or_ge 0 σ with hσ | hσ
    · refine (PP_abs_le hσ.le (C := 1 / Real.sqrt σ * M) (by positivity)
        (fun w => gap_hk_bd hσ _ (b s w)) x).trans (le_of_eq (by ring))
    · have h0 : ∀ y, heatKernel σ y = 0 := fun y => by
        have : Real.sqrt (2 * Real.pi * σ) = 0 :=
          Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hσ)
        simp [heatKernel, this]
      simp [PP, h0, Real.sqrt_eq_zero_of_nonpos hσ]
private lemma gap_J_hier {U : ℝ → Multiset ℝ → ℝ} {CU : ℝ} (hU : IsU U CU) :
    Hier 1 (gap_J U) (fun n _ _ => (n : ℝ)) := by
  intro n x t ht ht1
  let D : Fin n → Fin n → ℝ → (Fin n → ℝ) → ℝ := fun i j s w =>
    U s (ce w j) - U s (cf (Function.update w j (w i)))
  have hD : ∀ i j, gap_Nice (D i j) := gap_diff (gap_UN hU)
  let K : Fin n → Fin n → ℝ → ℝ → ℝ := fun i j σ s =>
    PP σ (fun w => heatKernel σ (x j - w i) * D i j s w) x
  have hT : ∀ i j, IntervalIntegrable (fun ρ => ∫ s in (0 : ℝ)..ρ, K i j (ρ - s) s) volume 0 t ∧
      ∫ ρ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..ρ, K i j (ρ - s) s =
        ∫ s in (0 : ℝ)..t, ∫ ρ in (0 : ℝ)..s, K i j (t - s) ρ := fun i j => by
    obtain ⟨h1, M, h2⟩ := gap_K (hD i j) x i j
    exact gap_tri h1 h2 ht.le
  have e1 : gap_J U t (cf x) = ∫ ρ in (0 : ℝ)..t, ((n : ℝ) +
      ∑ i, ∑ j ∈ Finset.Ioi i, ∫ s in (0 : ℝ)..ρ, K i j (ρ - s) s) := by
    rw [gap_J_eq U ht.le ht1]
    refine gap_congr ht.le fun ρ hρ hρt => ?_
    rw [hU.hier n x ρ hρ (hρt.le.trans ht1)]
    simp only [hU.zero, cf_card]
    rw [PP_const hρ]
    have : ∫ s in (0 : ℝ)..ρ, PP (ρ - s) (fun _ : Fin n → ℝ => (0 : ℝ)) x = 0 := by simp [PP]
    rw [this, add_zero]
  have e2 : ∀ i j, ∫ s in (0 : ℝ)..t, PP (t - s) (fun w => heatKernel (t - s) (x j - w i) *
      (gap_J U s (ce w j) - gap_J U s (cf (Function.update w j (w i))))) x =
        ∫ s in (0 : ℝ)..t, ∫ ρ in (0 : ℝ)..s, K i j (t - s) ρ := fun i j => by
    refine gap_congr ht.le fun s hs hst => ?_
    rw [← gap_fub (hD i j) (sub_pos.2 hst) hs.le]
    congr 1
    ext w
    rw [gap_J_eq U hs.le (hst.le.trans ht1), gap_J_eq U hs.le (hst.le.trans ht1),
      ← intervalIntegral.integral_sub (gap_U_int hU _ _) (gap_U_int hU _ _)]
  have e3 : ∫ s in (0 : ℝ)..t, PP (t - s) (fun _ : Fin n → ℝ => (n : ℝ)) x = t * n := by
    rw [gap_congr ht.le fun s _ hst => PP_const (sub_pos.2 hst) (n : ℝ) x]
    simp
  have e4 : PP t (fun w : Fin n → ℝ => gap_J U 0 (cf w)) x = 0 := by
    simp [gap_J_eq U le_rfl zero_le_one, PP]
  rw [e1, e3, e4]
  simp only [e2, ← (hT _ _).2]
  have hS := fun i => gap_sum_int (Finset.Ioi i) fun j => (hT i j).1
  rw [intervalIntegral.integral_add intervalIntegrable_const (gap_sum_int Finset.univ hS),
    intervalIntegral.integral_finsetSum fun i _ => hS i]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact intervalIntegral.integral_finsetSum fun j _ => (hT i j).1
private lemma gap_J_rep {U : ℝ → Multiset ℝ → ℝ} {CU : ℝ} (hU : IsU U CU) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (k : ℕ) (x : ℝ) :
    gap_J U η (Multiset.replicate k x) ≤ 2 * CU * Real.sqrt η := by
  rw [gap_J_eq U hη.le hη1, ← (gap_sqrt CU hη.le).2]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hη.le (gap_U_int hU _ _)
    (gap_sqrt CU hη.le).1
    fun ρ hρ => hU.rep ρ hρ.1 (hρ.2.le.trans hη1) k x
section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {B f : ℝ → ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → ℝ → Ω → ℝ} {n : ℕ}
private lemma gap_prod_mem (h : Sol B f P F u) (t : ℝ≥0) (L : Multiset ℝ) (ω : Ω) :
    (L.map fun x => u t x ω).prod ∈ Icc (0 : ℝ) 1 := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact ⟨mul_nonneg (h.mem t a ω).1 ih.1,
      (mul_le_mul (h.mem t a ω).2 ih.2 ih.1 zero_le_one).trans (one_mul 1).le⟩
private lemma gap_mom_mem (h : Sol B f P F u) (t : ℝ≥0) (L : Multiset ℝ) :
    mom P (fun _ => 1) u t L ∈ Icc (0 : ℝ) 1 := by
  have := h.prob
  unfold mom
  refine ⟨integral_nonneg fun ω => by simpa using (gap_prod_mem h t L ω).1, ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := P) (C := 1)
    (f := fun ω => (1 : ℝ) * (L.map fun x => u t x ω).prod) (.of_forall fun ω => by
      have := gap_prod_mem h t L ω
      rw [one_mul, Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2)
  simpa using (le_abs_self _).trans this
private lemma gap_fm (h : Sol B f P F u) (s₀ : ℝ≥0) (k : Fin n) :
    Measurable fun q : (ℝ × (Fin n → ℝ)) × Ω => u (s₀ + q.1.1.toNNReal) (q.1.2 k) q.2 := by
  have hu : Measurable (fun p : (ℝ≥0 × ℝ) × Ω => u p.1.1 p.1.2 p.2) :=
    field_meas (fun t x => (h.adapted t x).mono (F.le t) le_rfl) h.cont
  have h1 : Measurable fun q : (ℝ × (Fin n → ℝ)) × Ω => s₀ + q.1.1.toNNReal :=
    measurable_const.add (measurable_fst.comp measurable_fst).real_toNNReal
  have h2 : Measurable fun q : (ℝ × (Fin n → ℝ)) × Ω => q.1.2 k :=
    (measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)
  exact hu.comp ((h1.prodMk h2).prodMk measurable_snd)
private lemma gap_momN (h : Sol B f P F u) (s₀ : ℝ≥0) :
    gap_VN (fun r L => mom P (fun _ => 1) u (s₀ + r.toNNReal) L) := by
  have := h.prob
  refine ⟨fun n => ?_, 1, zero_le_one, fun s L => ?_⟩
  · have hm : Measurable (Function.uncurry fun (p : ℝ × (Fin n → ℝ)) (ω : Ω) =>
        (1 : ℝ) * ((cf p.2).map (fun x => u (s₀ + p.1.toNNReal) x ω)).prod) := by
      refine measurable_const.mul ?_
      simp only [cf, Multiset.map_map]
      exact Finset.measurable_prod (Finset.univ : Finset (Fin n)) fun k _ => gap_fm h s₀ k
    exact (hm.stronglyMeasurable.integral_prod_right (ν := P)).measurable
  · have := gap_mom_mem h (s₀ + s.toNNReal) L
    rw [abs_of_nonneg this.1]
    have : (0 : ℝ) ≤ L.card := by positivity
    linarith [this, (gap_mom_mem h (s₀ + s.toNNReal) L).2]
private noncomputable def gap_N (P : Measure Ω) (B : ℝ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) (s₀ : ℝ≥0)
    (n : ℕ) (r : ℝ) (w : Fin n → ℝ) : ℝ :=
  ∑ i, ∫ ω, (1 : ℝ) * (B (u (s₀ + r.toNNReal) (w i) ω) *
        ((ce w i).map (fun x => u (s₀ + r.toNNReal) x ω)).prod) ∂P
private lemma gap_N_bd {C : ℝ} (hBb : ∀ z ∈ Icc (0 : ℝ) 1, |B z| ≤ C) (h : Sol B f P F u)
    (s₀ : ℝ≥0) (n : ℕ) (r : ℝ) (w : Fin n → ℝ) : |gap_N P B u s₀ n r w| ≤ C * n := by
  have := h.prob
  have hC : 0 ≤ C := (abs_nonneg _).trans (hBb 0 (by simp))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ C fun i _ => ?_).trans (by simp [mul_comm])
  have := norm_integral_le_of_norm_le_const (μ := P) (C := C)
    (f := fun ω => (1 : ℝ) * (B (u (s₀ + r.toNNReal) (w i) ω) *
        ((ce w i).map (fun x => u (s₀ + r.toNNReal) x ω)).prod)) (.of_forall fun ω => by
      have h1 := gap_prod_mem h (s₀ + r.toNNReal) (ce w i) ω
      rw [one_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1.1]
      exact (mul_le_mul (hBb _ (h.mem _ _ ω)) h1.2 h1.1 hC).trans (mul_one C).le)
  simpa using this
private lemma gap_N_meas (hB : Measurable B) (h : Sol B f P F u) (s₀ : ℝ≥0) (n : ℕ) :
    Measurable fun p : ℝ × (Fin n → ℝ) => gap_N P B u s₀ n p.1 p.2 := by
  have := h.prob
  refine Finset.measurable_sum _ fun i _ => ?_
  have hm : Measurable (Function.uncurry fun (p : ℝ × (Fin n → ℝ)) (ω : Ω) =>
      (1 : ℝ) * (B (u (s₀ + p.1.toNNReal) (p.2 i) ω) *
        ((ce p.2 i).map (fun x => u (s₀ + p.1.toNNReal) x ω)).prod)) := by
    refine measurable_const.mul ((hB.comp (gap_fm h s₀ i)).mul ?_)
    simp only [ce, Multiset.map_map]
    exact Finset.measurable_prod ((Finset.univ : Finset (Fin n)).erase i) fun k _ => gap_fm h s₀ k
  exact (hm.stronglyMeasurable.integral_prod_right (ν := P)).measurable
end
private theorem gap {U : ℝ → Multiset ℝ → ℝ} {CU : ℝ} (hU : IsU U CU) {Ω : Type*}
    [mΩ : MeasurableSpace Ω]
    {B f : ℝ → ℝ} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → ℝ → Ω → ℝ} (hB : Measurable B)
    {C : ℝ} (hBb : ∀ z ∈ Icc (0 : ℝ) 1, |B z| ≤ C) (h : Sol B f P F u) (t : ℝ≥0) (η : ℝ)
        (hη : 0 < η)
    (hη1 : η ≤ 1) (hηt : η ≤ t) (x : ℝ) (j j' : ℕ) (hj : j ≤ j') :
    ∫ ω, (u t x ω ^ j - u t x ω ^ j') ∂P ≤
      U η (Multiset.replicate j' x) - U η (Multiset.replicate j x) + 4 * CU * C * Real.sqrt η := by
  have := h.prob
  have hC : 0 ≤ C := (abs_nonneg _).trans (hBb 0 (by simp))
  set s₀ : ℝ≥0 := t - η.toNNReal with hs₀
  have hst : s₀ + η.toNNReal = t := tsub_add_cancel_of_le (Real.toNNReal_le_iff_le_coe.2 hηt)
  set a : ℝ → Multiset ℝ → ℝ := fun r L => mom P (fun _ => 1) u (s₀ + r.toNNReal) L with ha
  have haN : gap_VN a := gap_momN h s₀
  have hNN : ∀ n, gap_Nice (gap_N P B u s₀ n) := fun n =>
    ⟨gap_N_meas hB h s₀ n, C * n, by positivity, fun s w => gap_N_bd hBb h s₀ n s w⟩
  have ha1 : Hier 1 a (gap_N P B u s₀) :=
    hier_of_sol hB hBb h s₀ (fun _ => 1) measurable_const (by simp) 1
  have hnn : ∀ n : ℕ, gap_Nice (fun (_ : ℝ) (_ : Fin n → ℝ) => (n : ℝ)) := fun n =>
    ⟨measurable_const, n, by positivity, by simp⟩
  have hb := gap_hier_lin haN (gap_UN hU) hNN (fun _ => gap_nice0) ha1 hU.hier 1
  have hbN := gap_VN_lin haN (gap_UN hU) 1
  have hb0 := fun n => gap_nice_lin (hNN n) (gap_nice0 (n := n)) 1
  have hp := fun c => gap_hier_lin hbN (gap_JN hU) hb0 hnn hb (gap_J_hier hU) c
  have key := gap_main (gap_VN_lin hbN (gap_JN hU) C) (gap_VN_lin hbN (gap_JN hU) (-C))
    (fun n => gap_nice_lin (hb0 n) (hnn n) C) (fun n => gap_nice_lin (hb0 n) (hnn n) (-C))
    (hp C) (hp (-C)) (fun n s w => by linarith [(abs_le.1 (gap_N_bd hBb h s₀ n s w)).1])
    (fun n s w => by linarith [(abs_le.1 (gap_N_bd hBb h s₀ n s w)).2]) (fun L L' hL => by
      rw [gap_J_eq U le_rfl zero_le_one, gap_J_eq U le_rfl zero_le_one, hU.zero, hU.zero]
      simp only [intervalIntegral.integral_same]
      rcases eq_or_ne L L' with e | e
      · rw [e]; linarith
      · have h1 : (L.card : ℝ) + 1 ≤ L'.card := by
          exact_mod_cast Multiset.card_lt_card (lt_of_le_of_ne hL e)
        have h2 := (gap_mom_mem h (s₀ + (0 : ℝ).toNNReal) L).2
        have h3 := (gap_mom_mem h (s₀ + (0 : ℝ).toNNReal) L').1
        simp only [ha]
        linarith) η hη hη1 (Multiset.replicate j x) (Multiset.replicate j' x)
      ((Multiset.replicate_le_replicate x).2 hj)
  have hJ := gap_J_rep hU hη hη1 j x
  have hJ' := gap_J_rep hU hη hη1 j' x
  have hr : ∀ k : ℕ, a η (Multiset.replicate k x) = ∫ ω, u t x ω ^ k ∂P := fun k => by
    simp [ha, mom, hst]
  have hint : ∀ k : ℕ, Integrable (fun ω => u t x ω ^ k) P := fun k => by
    refine Integrable.of_bound (C := 1)
      (((h.adapted t x).mono (F.le t) le_rfl).pow_const k).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg (h.mem t x ω).1]
    exact pow_le_one₀ (h.mem t x ω).1 (h.mem t x ω).2
  rw [integral_sub (hint j) (hint j'), ← hr j, ← hr j']
  nlinarith [mul_le_mul_of_nonneg_left hJ hC, mul_le_mul_of_nonneg_left hJ' hC]

/-! ### Propagation of equal moments -/

private lemma uni_ml1 {a b : ℝ} (ha : a ≤ 1) (h0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left h0 ha).trans hb
/-- right-hand side of the hierarchy -/
private noncomputable def uniOp {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (a : (Fin n → ℝ) → ℝ)
    (S : ℝ → (Fin n → ℝ) → ℝ) (φ : Fin n → Fin n → ℝ → (Fin n → ℝ) → ℝ) : ℝ :=
  PP t a x + (∫ s in (0 : ℝ)..t, PP (t - s) (S s) x) +
    ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∫ s in (0 : ℝ)..t, PP (t - s)
      (fun w => heatKernel (t - s) (x j - w i) * φ i j s w) x
/-- bounded measurable -/
private def uniBM {n : ℕ} (φ : ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  Measurable (fun p : ℝ × (Fin n → ℝ) => φ p.1 p.2) ∧ ∃ C, ∀ s w, |φ s w| ≤ C
private lemma uniBM.lin {n : ℕ} {φ ψ : ℝ → (Fin n → ℝ) → ℝ} (h : uniBM φ) (h' : uniBM ψ) (α β : ℝ) :
    uniBM (fun s w => α * φ s w + β * ψ s w) := by
  obtain ⟨m, C, hC⟩ := h
  obtain ⟨m', C', hC'⟩ := h'
  refine ⟨(m.const_mul α).add (m'.const_mul β), |α| * C + |β| * C', fun s w => ?_⟩
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hC s w) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hC' s w) (abs_nonneg _))
private lemma uni_ic {t : ℝ} (ht : 0 ≤ t) {f g : ℝ → ℝ} (h : ∀ s, 0 < s → s < t → f s = g s) :
    ∫ s in (0 : ℝ)..t, f s = ∫ s in (0 : ℝ)..t, g s := by
  apply intervalIntegral.integral_congr_ae
  have h1 : ∀ᵐ s : ℝ, s ≠ t := by
    rw [ae_iff]
    simp
  filter_upwards [h1] with s hs hs'
  rw [uIoc_of_le ht] at hs'
  exact h s hs'.1 (lt_of_le_of_ne hs'.2 hs)
private lemma uniPP_lin {n : ℕ} {r : ℝ} (hr : 0 < r) {ψ φ : (Fin n → ℝ) → ℝ} (hψ : Measurable ψ)
    (hφ : Measurable φ) {C C' : ℝ} (hC : ∀ w, |ψ w| ≤ C) (hC' : ∀ w, |φ w| ≤ C') (α β : ℝ)
    (x : Fin n → ℝ) : PP r (fun w => α * ψ w + β * φ w) x = α * PP r ψ x + β * PP r φ x := by
  unfold PP
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((PP_integrable hr hψ hC x).const_mul α) ((PP_integrable hr hφ hC' x).const_mul β)]
  congr 1
  ext w
  ring
private lemma uni_hk_abs {r : ℝ} (hr : 0 < r) (y : ℝ) {c C : ℝ} (hc : |c| ≤ C) :
    |heatKernel r y * c| ≤ 1 / Real.sqrt r * C := by
  rw [abs_mul, abs_of_nonneg (hk_nonneg r y)]
  exact mul_le_mul (hk_le_one_div_sqrt hr y) hc (abs_nonneg _) (by positivity)
private lemma uni_col_meas {n : ℕ} (r y : ℝ) (i : Fin n) {φ : (Fin n → ℝ) → ℝ} (hφ : Measurable φ) :
    Measurable (fun w : Fin n → ℝ => heatKernel r (y - w i) * φ w) :=
  ((hk_cont r).measurable.comp (measurable_const.sub (measurable_pi_apply i))).mul hφ
private lemma uniOp_lin {n : ℕ} {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) {a a' : (Fin n → ℝ) → ℝ}
    {S S' : ℝ → (Fin n → ℝ) → ℝ} {φ φ' : Fin n → Fin n → ℝ → (Fin n → ℝ) → ℝ}
    (ha : uniBM (fun _ => a)) (ha' : uniBM (fun _ => a')) (hS : uniBM S) (hS' : uniBM S')
    (hφ : ∀ i j, uniBM (φ i j)) (hφ' : ∀ i j, uniBM (φ' i j)) (α β : ℝ) :
    uniOp t x (fun w => α * a w + β * a' w) (fun s w => α * S s w + β * S' s w)
      (fun i j s w => α * φ i j s w + β * φ' i j s w) =
    α * uniOp t x a S φ + β * uniOp t x a' S' φ' := by
  have sec : ∀ {φ : ℝ → (Fin n → ℝ) → ℝ}, uniBM φ → ∀ s, Measurable (φ s) := fun h s =>
    h.1.comp (measurable_const.prodMk measurable_id)
  have e1 : PP t (fun w => α * a w + β * a' w) x = α * PP t a x + β * PP t a' x := by
    obtain ⟨C, hC⟩ := ha.2
    obtain ⟨C', hC'⟩ := ha'.2
    exact uniPP_lin ht (sec ha 0) (sec ha' 0) (hC 0) (hC' 0) α β x
  have e2 : (∫ s in (0 : ℝ)..t, PP (t - s) (fun w => α * S s w + β * S' s w) x) =
      α * (∫ s in (0 : ℝ)..t, PP (t - s) (S s) x) + β * ∫ s in (0 : ℝ)..t, PP (t - s) (S' s) x := by
    obtain ⟨C, hC⟩ := hS.2
    obtain ⟨C', hC'⟩ := hS'.2
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((PP_src_intble hS.1 hC t ht.le x).const_mul α)
        ((PP_src_intble hS'.1 hC' t ht.le x).const_mul β)]
    exact uni_ic ht.le fun s _ h2 => uniPP_lin (sub_pos.2 h2) (sec hS s) (sec hS' s) (hC s) (hC' s)
      α β x
  have e3 : ∀ i j, (∫ s in (0 : ℝ)..t, PP (t - s) (fun w => heatKernel (t - s) (x j - w i) *
      (α * φ i j s w + β * φ' i j s w)) x) =
      α * (∫ s in (0 : ℝ)..t, PP (t - s) (fun w => heatKernel (t - s) (x j - w i) * φ i j s w) x) +
      β * ∫ s in (0 : ℝ)..t, PP (t - s) (fun w =>
        heatKernel (t - s) (x j - w i) * φ' i j s w) x := by
    intro i j
    obtain ⟨C, hC⟩ := (hφ i j).2
    obtain ⟨C', hC'⟩ := (hφ' i j).2
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((PP_col_intble (hφ i j).1 hC t ht.le x i j).const_mul α)
        ((PP_col_intble (hφ' i j).1 hC' t ht.le x i j).const_mul β)]
    refine uni_ic ht.le fun s _ h2 => ?_
    rw [← uniPP_lin (sub_pos.2 h2) (uni_col_meas _ _ i (sec (hφ i j) s))
      (uni_col_meas _ _ i (sec (hφ' i j) s)) (fun w => uni_hk_abs (sub_pos.2 h2) _ (hC s w))
      (fun w => uni_hk_abs (sub_pos.2 h2) _ (hC' s w)) α β x]
    congr 1
    ext w
    ring
  unfold uniOp
  rw [e1, e2]
  simp_rw [e3, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
private lemma uniOp_congr {n : ℕ} {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) {a a' : (Fin n → ℝ) → ℝ}
    {S S' : ℝ → (Fin n → ℝ) → ℝ} {φ φ' : Fin n → Fin n → ℝ → (Fin n → ℝ) → ℝ}
    (ha : ∀ w, a w = a' w) (hS : ∀ s w, 0 < s → s < t → S s w = S' s w)
    (hφ : ∀ i j s w, 0 < s → s < t → φ i j s w = φ' i j s w) :
    uniOp t x a S φ = uniOp t x a' S' φ' := by
  unfold uniOp
  rw [funext ha]
  congr 1
  · congr 1
    refine uni_ic ht.le fun s h1 h2 => ?_
    rw [funext fun w => hS s w h1 h2]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine uni_ic ht.le fun s h1 h2 => ?_
    congr 1
    ext w
    rw [hφ i j s w h1 h2]
/-! time integration -/
private lemma uni_sqrt_int {τ : ℝ} (hτ : 0 ≤ τ) :
    IntervalIntegrable (fun s : ℝ => 1 / Real.sqrt s) volume 0 τ := by
  have h := @intervalIntegral.intervalIntegrable_rpow' 0 τ (-(1 / 2)) (by norm_num)
  refine h.congr_ae ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc fun s hs => ?_
  rw [uIoc_of_le hτ] at hs
  simp only [Real.rpow_neg hs.1.le, Real.sqrt_eq_rpow, one_div]
private lemma uni_sqrt_val {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ s in (0 : ℝ)..τ, 1 / Real.sqrt s = 2 * Real.sqrt τ := by
  have h := @integral_rpow 0 τ (-(1 / 2)) (Or.inl (by norm_num))
  have e : ∫ s in (0 : ℝ)..τ, 1 / Real.sqrt s = ∫ s in (0 : ℝ)..τ, s ^ (-(1 / 2) : ℝ) := by
    refine uni_ic hτ fun s h0 _ => ?_
    rw [Real.rpow_neg h0.le, Real.sqrt_eq_rpow, one_div]
  rw [e, h, Real.sqrt_eq_rpow]
  norm_num
  ring
private noncomputable def uniq {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) (φ : ℝ → (Fin n → ℝ) → ℝ)
    (σ ρ : ℝ) : ℝ := PP σ (fun w => heatKernel σ (x j - w i) * φ ρ w) x
private lemma uni_ker_meas {n : ℕ} (x : Fin n → ℝ) : Measurable (fun p : ℝ × (Fin n → ℝ) =>
    ∏ i, heatKernel p.1 (x i - p.2 i)) := by
  refine Finset.measurable_prod _ fun i _ => ?_
  exact hk_meas.comp (measurable_fst.prodMk
    (measurable_const.sub ((measurable_pi_apply i).comp measurable_snd)))
private lemma uniq_meas {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) {φ : ℝ → (Fin n → ℝ) → ℝ}
    (hφ : uniBM φ) : Measurable (fun p : ℝ × ℝ => uniq x i j φ p.1 p.2) := by
  have h : Measurable (fun q : (ℝ × ℝ) × (Fin n → ℝ) => (∏ i, heatKernel q.1.1 (x i - q.2 i)) *
      (heatKernel q.1.1 (x j - q.2 i) * φ q.1.2 q.2)) := by
    refine ((uni_ker_meas x).comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (Measurable.mul ?_ ?_)
    · exact hk_meas.comp (measurable_fst.fst.prodMk (measurable_const.sub
        ((measurable_pi_apply i).comp measurable_snd)))
    · exact hφ.1.comp (measurable_fst.snd.prodMk measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right').measurable
private noncomputable def uniF (q : ℝ → ℝ → ℝ) (τ σ ρ : ℝ) : ℝ :=
  if 0 < σ ∧ 0 < ρ ∧ σ + ρ < τ then q σ ρ else 0
private lemma uniF_int {q : ℝ → ℝ → ℝ} {τ C : ℝ} (hτ : 0 ≤ τ)
    (hq : Measurable (fun p : ℝ × ℝ => q p.1 p.2))
    (hC : ∀ σ ρ, 0 < σ → |q σ ρ| ≤ 1 / Real.sqrt σ * C) :
    Integrable (Function.uncurry (uniF q τ)) (volume.prod volume) := by
  have g1 : Integrable (indicator (Ioc 0 τ) (fun s : ℝ => 1 / Real.sqrt s * C)) := by
    rw [integrable_indicator_iff measurableSet_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le hτ]
    exact (uni_sqrt_int hτ).mul_const C
  have g2 : Integrable (indicator (Ioc 0 τ) (fun _ : ℝ => (1 : ℝ))) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (by simp) (by simp)
  have ms : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < τ} := by
    simp only [Set.ofPred_and]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt (f := fun p : ℝ × ℝ => p.1 + p.2) (measurable_fst.add measurable_snd)
          measurable_const))
  refine (g1.mul_prod g2).mono' (Measurable.ite ms hq measurable_const).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  simp only [Function.uncurry, uniF]
  split_ifs with h
  · rw [indicator_of_mem (show p.1 ∈ Ioc 0 τ from ⟨h.1, by linarith⟩),
      indicator_of_mem (show p.2 ∈ Ioc 0 τ from ⟨h.2.1, by linarith⟩), mul_one]
    exact hC _ _ h.1
  · rw [norm_zero]
    have : 0 ≤ C := by
      have := (abs_nonneg _).trans (hC 1 0 one_pos)
      simpa using this
    refine mul_nonneg (indicator_nonneg (fun s _ => by positivity) _)
      (indicator_nonneg (fun s _ => zero_le_one) _)
private lemma uni_inner {q : ℝ → ℝ → ℝ} {τ t : ℝ} (h : t < τ) (h0 : 0 ≤ t) :
    ∫ s, uniF q τ (t - s) s = ∫ s in (0 : ℝ)..t, q (t - s) s := by
  rw [intervalIntegral.integral_of_le h0, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  congr 1
  ext s
  unfold uniF
  by_cases hs : s ∈ Ioo 0 t
  · rw [indicator_of_mem hs, ite_eq_left ⟨sub_pos.2 hs.2, hs.1, by linarith⟩]
  · rw [indicator_of_notMem hs, ite_eq_right fun h' => hs ⟨h'.2.1, by linarith [h'.1]⟩]
private lemma uni_inner' {q : ℝ → ℝ → ℝ} {τ σ : ℝ} (h : 0 < σ) (h0 : σ ≤ τ) :
    ∫ s, uniF q τ σ s = ∫ s in (0 : ℝ)..(τ - σ), q σ s := by
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  congr 1
  ext s
  unfold uniF
  by_cases hs : s ∈ Ioo 0 (τ - σ)
  · rw [indicator_of_mem hs, ite_eq_left ⟨h, hs.1, by linarith [hs.2]⟩]
  · rw [indicator_of_notMem hs, ite_eq_right fun h' => hs ⟨h'.2.1, by linarith [h'.2.2]⟩]
private lemma uni_outer {g : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (h : ∀ t, t ∉ Ioo 0 τ → g t = 0) :
    ∫ t, g t = ∫ t in (0 : ℝ)..τ, g t := by
  rw [intervalIntegral.integral_of_le hτ, integral_Ioc_eq_integral_Ioo,
    setIntegral_eq_integral_of_forall_compl_eq_zero h]
private lemma uni_fub {q : ℝ → ℝ → ℝ} {τ C : ℝ} (hτ : 0 ≤ τ)
    (hq : Measurable (fun p : ℝ × ℝ => q p.1 p.2))
    (hC : ∀ σ ρ, 0 < σ → |q σ ρ| ≤ 1 / Real.sqrt σ * C) :
    IntervalIntegrable (fun t => ∫ s in (0 : ℝ)..t, q (t - s) s) volume 0 τ ∧
    ∫ t in (0 : ℝ)..τ, ∫ s in (0 : ℝ)..t, q (t - s) s =
      ∫ s in (0 : ℝ)..τ, ∫ ρ in (0 : ℝ)..s, q (τ - s) ρ := by
  have hF := uniF_int hτ hq hC
  have hG : Integrable (Function.uncurry fun t s => uniF q τ (t - s) s) (volume.prod volume) :=
    (measurePreserving_sub_prod (volume : Measure ℝ)
      (volume : Measure ℝ)).integrable_comp_of_integrable hF
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hτ]
    refine (hG.integral_prod_left.integrableOn (s := Ioo 0 τ)).congr_fun (fun t ht => ?_)
      measurableSet_Ioo
    exact uni_inner ht.2 ht.1.le
  · have l : ∫ t in (0 : ℝ)..τ, ∫ s in (0 : ℝ)..t, q (t - s) s = ∫ t, ∫ s, uniF q τ (t - s) s := by
      rw [uni_outer hτ]
      · exact uni_ic hτ fun t h1 h2 => (uni_inner h2 h1.le).symm
      · intro t ht
        rw [integral_eq_zero_of_ae]
        refine ae_of_all _ fun s => ?_
        exact ite_eq_right fun h => ht ⟨by linarith [h.1, h.2.1], by linarith [h.2.2]⟩
    have r : ∫ s in (0 : ℝ)..τ, ∫ ρ in (0 : ℝ)..s, q (τ - s) ρ = ∫ σ, ∫ ρ, uniF q τ σ ρ := by
      rw [uni_outer hτ]
      · have := intervalIntegral.integral_comp_sub_left (a := 0) (b := τ)
          (fun σ => ∫ ρ in (0 : ℝ)..(τ - σ), q σ ρ) τ
        simp only [sub_sub_cancel, sub_zero, sub_self] at this
        rw [this]
        exact uni_ic hτ fun t h1 h2 => (uni_inner' h1 h2.le).symm
      · intro t ht
        rw [integral_eq_zero_of_ae]
        refine ae_of_all _ fun s => ?_
        exact ite_eq_right fun h => ht ⟨h.1, by linarith [h.2.1, h.2.2]⟩
    rw [l, r, integral_integral_swap hG, integral_integral_swap hF]
    congr 1
    ext s
    exact integral_sub_right_eq_self (fun t => uniF q τ t s) s
private lemma uni_key {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (x : Fin n → ℝ) (i j : Fin n)
    {φ : ℝ → (Fin n → ℝ) → ℝ} (hφ : uniBM φ) :
    IntervalIntegrable (fun t => ∫ s in (0 : ℝ)..t,
      PP (t - s) (fun w => heatKernel (t - s) (x j - w i) * φ s w) x) volume 0 τ ∧
    ∫ t in (0 : ℝ)..τ, ∫ s in (0 : ℝ)..t,
      PP (t - s) (fun w => heatKernel (t - s) (x j - w i) * φ s w) x =
      ∫ s in (0 : ℝ)..τ, PP (τ - s) (fun w => heatKernel (τ - s) (x j - w i) *
        ∫ ρ in (0 : ℝ)..s, φ ρ w) x := by
  obtain ⟨hm, C, hC⟩ := hφ
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have hb : ∀ σ ρ, 0 < σ → |uniq x i j φ σ ρ| ≤ 1 / Real.sqrt σ * C := fun σ ρ h =>
    PP_abs_le h.le (by positivity) (fun w => uni_hk_abs h _ (hC ρ w)) x
  obtain ⟨h1, h2⟩ := uni_fub hτ (uniq_meas x i j ⟨hm, C, hC⟩) hb
  refine ⟨h1, h2.trans (uni_ic hτ fun s h0 hs => ?_)⟩
  have hr : 0 < τ - s := sub_pos.2 hs
  have ik : Integrable (fun w : Fin n → ℝ => (∏ i, heatKernel (τ - s) (x i - w i)) *
      (heatKernel (τ - s) (x j - w i) * 1)) :=
    PP_integrable hr (uni_col_meas _ _ i measurable_const)
      (fun w => uni_hk_abs hr _ (by simp : |(1 : ℝ)| ≤ 1)) x
  have ii : Integrable (Function.uncurry fun (ρ : ℝ) (w : Fin n → ℝ) =>
      (∏ i, heatKernel (τ - s) (x i - w i)) * (heatKernel (τ - s) (x j - w i) * φ ρ w))
      ((volume.restrict (Set.uIoc 0 s)).prod volume) := by
    have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 s)) := by
      rw [uIoc_of_le h0.le]
      infer_instance
    have i1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.uIoc 0 s)) :=
      integrable_const _
    have := (i1.mul_prod ik).bdd_mul
      hm.aestronglyMeasurable (ae_of_all _ fun p => hC p.1 p.2)
    refine this.congr (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry]
    ring
  unfold uniq PP
  rw [intervalIntegral_integral_swap ii]
  congr 1
  ext w
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
/-! the integrated number of particles -/
private noncomputable def uniV (U : ℝ → Multiset ℝ → ℝ) (r : ℝ) (L : Multiset ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..(max 0 (min r 1)), U ρ L
private lemma uniV_eq (U : ℝ → Multiset ℝ → ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (L : Multiset ℝ) :
    uniV U r L = ∫ ρ in (0 : ℝ)..r, U ρ L := by
  unfold uniV
  rw [min_eq_left h1, max_eq_right h0]
section
variable {U : ℝ → Multiset ℝ → ℝ} {CU : ℝ} (hU : IsU U CU)
include hU
private lemma uniU_ii (L : Multiset ℝ) (a b : ℝ) :
    IntervalIntegrable (fun ρ => U ρ L) volume a b := by
  obtain ⟨x, hx⟩ := exists_cf L
  have hm : Measurable (fun ρ => U ρ L) := by
    have := (hU.meas L.card).comp (measurable_id.prodMk (measurable_const (a := x)))
    simpa only [Function.comp_def, hx, id] using this
  refine (intervalIntegrable_const (c := (L.card : ℝ))).mono_fun hm.aestronglyMeasurable
    (ae_of_all _ fun ρ => ?_)
  change ‖U ρ L‖ ≤ ‖(L.card : ℝ)‖
  rw [Real.norm_of_nonneg (hU.nonneg _ _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hU.le_card _ _
private lemma uniV_nonneg (r : ℝ) (L : Multiset ℝ) :
    0 ≤ uniV U r L :=
  intervalIntegral.integral_nonneg (le_max_left _ _) fun _ _ => hU.nonneg _ _
private lemma uniV_le (r : ℝ) (L : Multiset ℝ) :
    uniV U r L ≤ L.card := by
  have h1 : max 0 (min r 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
  have h0 : (0 : ℝ) ≤ max 0 (min r 1) := le_max_left _ _
  have h := intervalIntegral.integral_mono_on h0 (uniU_ii hU L 0 (max 0 (min r 1)))
    (intervalIntegrable_const (c := (L.card : ℝ))) fun ρ _ => hU.le_card ρ L
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  exact h.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) h1)
private lemma uniV_mono (r : ℝ) (L L' : Multiset ℝ) :
    uniV U r L ≤ uniV U r (L + L') :=
  intervalIntegral.integral_mono_on (le_max_left _ _) (uniU_ii hU _ _ _) (uniU_ii hU _ _ _)
    fun ρ _ => hU.mono ρ L L'
private lemma uniV_rep {r T : ℝ} (h0 : 0 ≤ r)
    (hr : r ≤ T) (hT : T ≤ 1) (k : ℕ) (x : ℝ) (L : Multiset ℝ) :
    uniV U r (Multiset.replicate k x + L) ≤ uniV U r L + 2 * CU * Real.sqrt T := by
  have h1 := hr.trans hT
  rw [uniV_eq U h0 h1, uniV_eq U h0 h1]
  have e1 : ∫ ρ in (0 : ℝ)..r, U ρ (Multiset.replicate k x + L) ≤
      ∫ ρ in (0 : ℝ)..r, (CU * (1 / Real.sqrt ρ) + U ρ L) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo h0 (uniU_ii hU _ _ _)
      (((uni_sqrt_int h0).const_mul CU).add (uniU_ii hU _ _ _)) fun ρ hρ => ?_
    refine (hU.sub ρ _ _).trans (add_le_add ?_ le_rfl)
    rw [mul_one_div]
    exact hU.rep ρ hρ.1 (hρ.2.le.trans h1) k x
  rw [intervalIntegral.integral_add ((uni_sqrt_int h0).const_mul CU) (uniU_ii hU _ _ _),
    intervalIntegral.integral_const_mul, uni_sqrt_val h0] at e1
  have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) hU.C_nonneg
  linarith
private lemma uniV_meas (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => uniV U p.1 (cf p.2)) := by
  have hm : Measurable (fun q : (ℝ × (Fin n → ℝ)) × ℝ =>
      if 0 < q.2 ∧ q.2 ≤ max 0 (min q.1.1 1) then U q.2 (cf q.1.2) else 0) := by
    refine Measurable.ite ?_ ((hU.meas n).comp (measurable_snd.prodMk measurable_fst.snd))
      measurable_const
    simp only [Set.ofPred_and]
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd
        (measurable_const.max (measurable_fst.fst.min measurable_const)))
  have e : (fun p : ℝ × (Fin n → ℝ) => uniV U p.1 (cf p.2)) = fun p => ∫ ρ,
      if 0 < ρ ∧ ρ ≤ max 0 (min p.1 1) then U ρ (cf p.2) else 0 := by
    ext p
    unfold uniV
    rw [intervalIntegral.integral_of_le (le_max_left _ _), ← integral_indicator measurableSet_Ioc]
    simp only [indicator_apply, mem_Ioc]
  rw [e]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable
end
private lemma uni_ce_meas {a : ℝ → Multiset ℝ → ℝ}
    (h : ∀ n : ℕ, Measurable (fun p : ℝ × (Fin n → ℝ) => a p.1 (cf p.2))) {n : ℕ} (j : Fin n)
    (k : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => a p.1 (Multiset.replicate k (p.2 j) + ce p.2 j)) := by
  obtain ⟨m, φ, -, hφ⟩ := rep_ce_eq j k
  simp only [hφ]
  exact (h m).comp (measurable_fst.prodMk (Measurable.of_eval fun i =>
    (measurable_pi_apply (φ i)).comp measurable_snd))
private lemma uni_up_meas {a : ℝ → Multiset ℝ → ℝ}
    (h : ∀ n : ℕ, Measurable (fun p : ℝ × (Fin n → ℝ) => a p.1 (cf p.2))) {n : ℕ} (i j : Fin n) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => a p.1 (cf (Function.update p.2 j (p.2 i)))) := by
  refine (h n).comp (measurable_fst.prodMk
    (Measurable.of_eval (f := fun p : ℝ × (Fin n → ℝ) => Function.update p.2 j (p.2 i))
      fun l => ?_))
  rcases eq_or_ne l j with rfl | hl
  · simp only [Function.update_self]
    exact (measurable_pi_apply i).comp measurable_snd
  · simp only [Function.update_of_ne hl]
    exact (measurable_pi_apply l).comp measurable_snd
/-- collision term of a function on configurations -/
private def uniC (a : ℝ → Multiset ℝ → ℝ) {n : ℕ} (i j : Fin n) (s : ℝ) (w : Fin n → ℝ) : ℝ :=
  a s (ce w j) - a s (cf (Function.update w j (w i)))
private lemma uniC_BM {a : ℝ → Multiset ℝ → ℝ}
    (h : ∀ n : ℕ, Measurable (fun p : ℝ × (Fin n → ℝ) => a p.1 (cf p.2))) {b : ℕ → ℝ}
    (hb : ∀ s L, |a s L| ≤ b L.card) {n : ℕ} (i j : Fin n) : uniBM (uniC a i j) := by
  refine ⟨?_, b (n - 1) + b n, fun s w => ?_⟩
  · have := (uni_ce_meas h j 0).sub (uni_up_meas h i j)
    simp only [Multiset.replicate_zero, zero_add] at this
    exact this
  · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · simpa only [ce_card] using hb s (ce w j)
    · simpa only [cf_card] using hb s (cf (Function.update w j (w i)))
section
variable {U : ℝ → Multiset ℝ → ℝ} {CU : ℝ} (hU : IsU U CU)
include hU
private lemma uniU_eq {n : ℕ} (x : Fin n → ℝ)
    {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) : U r (cf x) = (n : ℝ) + ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
      ∫ s in (0 : ℝ)..r,
        PP (r - s) (fun w => heatKernel (r - s) (x j - w i) * uniC U i j s w) x := by
  have z : ∫ s in (0 : ℝ)..r, PP (r - s) (fun _ : Fin n → ℝ => (0 : ℝ)) x = 0 := by
    rw [uni_ic (g := fun _ => 0) h0.le fun s _ h => PP_const (sub_pos.2 h) 0 x]
    simp
  have h := hU.hier n x r h0 h1
  simp only [hU.zero, cf_card] at h
  rw [PP_const h0, z, add_zero] at h
  exact h
end
private lemma uni_sumint {n : ℕ} {t : ℝ} (c : ℝ) (g : Fin n → Fin n → ℝ → ℝ)
    (hg : ∀ i j, IntervalIntegrable (g i j) volume 0 t) :
    ∫ r in (0 : ℝ)..t, (c + ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, g i j r) =
      (∫ _ in (0 : ℝ)..t, c) + ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∫ r in (0 : ℝ)..t, g i j r := by
  have h1 : ∀ i : Fin n, IntervalIntegrable (fun r => ∑ j ∈ Finset.Ioi i, g i j r) volume 0 t :=
    fun i => by
      have := IntervalIntegrable.sum (Finset.Ioi i) fun j _ => hg i j
      simpa only [Finset.sum_fn] using this
  have h2 : IntervalIntegrable (fun r => ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, g i j r) volume 0 t := by
    have := IntervalIntegrable.sum (Finset.univ : Finset (Fin n)) fun i _ => h1 i
    simpa only [Finset.sum_fn] using this
  rw [intervalIntegral.integral_add intervalIntegrable_const h2,
    intervalIntegral.integral_finsetSum fun i _ => h1 i]
  congr 1
  exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_finsetSum fun j _ => hg i j
private lemma uniV_hier {U : ℝ → Multiset ℝ → ℝ} {CU : ℝ} (hU : IsU U CU) {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    uniV U t (cf x) = uniOp t x (fun _ => 0) (fun _ _ => (n : ℝ)) (uniC (uniV U)) := by
  have hBM : ∀ i j : Fin n, uniBM (uniC U i j) := fun i j =>
    uniC_BM hU.meas (b := fun n => n) (fun s L => by
      rw [abs_of_nonneg (hU.nonneg _ _)]
      exact hU.le_card _ _) i j
  have k1 := fun i j => (uni_key h0.le x i j (hBM i j)).1
  have k2 := fun i j => (uni_key h0.le x i j (hBM i j)).2
  have e1 : uniV U t (cf x) = (∫ _ in (0 : ℝ)..t, (n : ℝ)) + ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
      ∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..r,
        PP (r - s) (fun w => heatKernel (r - s) (x j - w i) * uniC U i j s w) x := by
    rw [uniV_eq U h0.le h1]
    exact (uni_ic h0.le fun r a b => uniU_eq hU x a (b.le.trans h1)).trans (uni_sumint _ _ k1)
  rw [e1]
  unfold uniOp
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [PP_const h0, zero_add]
    exact (uni_ic h0.le fun s _ h => PP_const (sub_pos.2 h) _ x).symm
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [k2 i j]
    refine uni_ic h0.le fun s hs0 hs1 => ?_
    refine congrArg (fun ψ => PP (t - s) ψ x) (funext fun w => ?_)
    refine congrArg (fun c => heatKernel (t - s) (x j - w i) * c) ?_
    unfold uniC
    rw [uniV_eq U hs0.le (hs1.le.trans h1), uniV_eq U hs0.le (hs1.le.trans h1),
      ← intervalIntegral.integral_sub (uniU_ii hU _ _ _) (uniU_ii hU _ _ _)]
section
variable {U : ℝ → Multiset ℝ → ℝ} {CU : ℝ} (hU : IsU U CU) {β R T : ℝ} (hβ : 0 ≤ β)
    (hR : 1 ≤ R) (hT1 : T ≤ 1) (hT : 2 * CU * Real.sqrt T * β ≤ 1 / 2) {d : ℝ → Multiset ℝ → ℝ}
    (hdm : ∀ n : ℕ, Measurable (fun p : ℝ × (Fin n → ℝ) => d p.1 (cf p.2)))
    (hdb : ∀ s L, |d s L| ≤ 2) {S : ∀ n : ℕ, ℝ → (Fin n → ℝ) → ℝ} (hSm : ∀ n, uniBM (S n))
    (hd : ∀ (n : ℕ) (x : Fin n → ℝ) (t : ℝ), 0 < t → t ≤ T →
      d t (cf x) = uniOp t x (fun _ => 0) (S n) (uniC d))
    (hS : ∀ (n : ℕ) (r : ℝ) (w : Fin n → ℝ) (A : ℝ), 0 < r → r ≤ T →
      (∀ (i : Fin n) (k : ℕ), |d r (Multiset.replicate k (w i) + ce w i)| ≤ R ^ (k + (n - 1)) * A) →
      |S n r w + n * β * d r (cf w)| ≤ n * β * R ^ n * A)
include hU hβ hR hT1 hT hdm hdb hSm hd hS
private lemma uni_cmp_step (K : ℕ)
    (ihK : ∀ (r : ℝ) (L : Multiset ℝ), 0 < r → r ≤ T →
      (K : ℝ) * |d r L| ≤ 4 * β * R ^ L.card * uniV U r L) (n : ℕ)
    (ihn : ∀ (r : ℝ) (L : Multiset ℝ), L.card + 1 = n → 0 < r → r ≤ T →
      ((K + 1 : ℕ) : ℝ) * |d r L| ≤ 4 * β * R ^ (n - 1) * uniV U r L) (r : ℝ) (L : Multiset ℝ)
    (hL : L.card = n) (h0 : 0 < r) (hr : r ≤ T) :
    ((K + 1 : ℕ) : ℝ) * |d r L| ≤ 4 * β * R ^ n * uniV U r L := by
  subst hL
  obtain ⟨x, hx⟩ := exists_cf L
  rw [← hx, cf_card]
  generalize L.card = n at x ihn
  clear hx L
  have hK0 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have pos : ∀ θ : ℝ, |θ| = ((K + 1 : ℕ) : ℝ) →
      0 ≤ 4 * β * R ^ n * uniV U r (cf x) + θ * d r (cf x) := by
    intro θ hθ
    obtain ⟨hSm1, CS, hCS⟩ := hSm n
    have hα : 0 ≤ 4 * β * R ^ n := by positivity
    have hCS0 : 0 ≤ CS := (abs_nonneg _).trans (hCS 0 0)
    have hVb : ∀ s (L : Multiset ℝ), |uniV U s L| ≤ (fun n : ℕ => (n : ℝ)) L.card := fun s L => by
      rw [abs_of_nonneg (uniV_nonneg hU _ _)]
      exact uniV_le hU _ _
    have hzb : ∀ s (L : Multiset ℝ), L.card ≤ n → |4 * β * R ^ n * uniV U s L + θ * d s L| ≤
        4 * β * R ^ n * n + |θ| * 2 := fun s L hL => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (4 * β * R ^ n), abs_mul θ, abs_of_nonneg hα]
      exact add_le_add (mul_le_mul_of_nonneg_left ((hVb s L).trans (Nat.cast_le.2 hL)) hα)
        (mul_le_mul_of_nonneg_left (hdb s L) (abs_nonneg _))
    have hzm : Measurable fun p : ℝ × (Fin n → ℝ) =>
        4 * β * R ^ n * uniV U p.1 (cf p.2) + θ * d p.1 (cf p.2) :=
      ((uniV_meas hU n).const_mul _).add ((hdm n).const_mul _)
    have hnb : 0 ≤ (n : ℝ) * β := by positivity
    refine cmp (T := T) (fun s w => 4 * β * R ^ n * uniV U s (cf w) + θ * d s (cf w)) (fun _ => 0)
      (fun s w => (4 * β * R ^ n * n + θ * S n s w) +
        n * β * (4 * β * R ^ n * uniV U s (cf w) + θ * d s (cf w)))
      (fun _ j s w => 4 * β * R ^ n * uniV U s (ce w j) + θ * d s (ce w j)) (n * β) hnb
      ((4 * β * R ^ n * n + |θ| * CS) + n * β * (4 * β * R ^ n * n + |θ| * 2) +
        (4 * β * R ^ n * n + |θ| * 2))
      hzm measurable_const ((measurable_const.add (hSm1.const_mul _)).add (hzm.const_mul _))
      (fun i j => ?_) (fun s w => ?_) (fun w => ?_) (fun s w => ?_) (fun i j s w => ?_)
      (fun _ => le_rfl) (fun s w hs0 hs1 => ?_) (fun i j s w _ hs0 hs1 => ?_) (fun i j s w c => ?_)
      (fun t x ht0 ht1 => ?_) r x h0 hr
    · have m1 := uni_ce_meas (uniV_meas hU) j 0
      have m2 := uni_ce_meas hdm j 0
      simp only [Multiset.replicate_zero, zero_add] at m1 m2
      exact (m1.const_mul _).add (m2.const_mul _)
    · refine (hzb s _ (cf_card w).le).trans (le_add_of_nonneg_left ?_)
      positivity
    · rw [abs_zero]
      positivity
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul ((n : ℝ) * β), abs_of_nonneg hnb]
      have h1 : |4 * β * R ^ n * n + θ * S n s w| ≤ 4 * β * R ^ n * n + |θ| * CS := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul θ, abs_of_nonneg (mul_nonneg hα (Nat.cast_nonneg n))]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hCS s w) (abs_nonneg _))
      have h2 := mul_le_mul_of_nonneg_left (hzb s _ (cf_card w).le) hnb
      have h3 : 0 ≤ 4 * β * R ^ n * n + |θ| * 2 := by positivity
      linarith
    · refine (hzb s _ ((ce_card w j).trans_le (Nat.sub_le _ _))).trans (le_add_of_nonneg_left ?_)
      positivity
    · have hV0 := uniV_nonneg hU s (cf w)
      have key := hS n s w
        ((4 * β * (uniV U s (cf w) + 2 * CU * Real.sqrt T) + 2) / ((K + 1 : ℕ) : ℝ))
        hs0 hs1 (fun i k => ?_)
      · have e : (K + 1 : ℕ) * |S n s w + n * β * d s (cf w)| ≤
            n * β * R ^ n * (4 * β * (uniV U s (cf w) + 2 * CU * Real.sqrt T) + 2) := by
          refine (mul_le_mul_of_nonneg_left key hK0.le).trans (le_of_eq ?_)
          field_simp
        rw [← hθ, ← abs_mul] at e
        have e' := (abs_le.1 e).1
        have hc : 0 ≤ (n : ℝ) * β * R ^ n := by positivity
        have h2 : 0 ≤ (n : ℝ) * β * R ^ n * (2 - 4 * (2 * CU * Real.sqrt T * β)) :=
          mul_nonneg hc (by linarith)
        nlinarith
      · rw [mul_div_assoc', le_div_iff₀ hK0]
        have i1 := ihK s (Multiset.replicate k (w i) + ce w i) hs0 hs1
        have i2 := uniV_rep hU hs0.le hs1 hT1 k (w i) (ce w i)
        have i3 : uniV U s (ce w i) ≤ uniV U s (cf w) := by
          have := uniV_mono hU s (ce w i) {w i}
          rwa [add_comm, Multiset.singleton_add, ← cf_eq_cons] at this
        rw [Multiset.card_add, Multiset.card_replicate, ce_card] at i1
        have hp : 1 ≤ R ^ (k + (n - 1)) := one_le_pow₀ hR
        have i4 := mul_le_mul_of_nonneg_left (i2.trans (add_le_add i3 le_rfl))
          (by positivity : 0 ≤ 4 * β * R ^ (k + (n - 1)))
        have i5 := hdb s (Multiset.replicate k (w i) + ce w i)
        push_cast
        nlinarith
    · have i1 := ihn s (ce w j) (by rw [ce_card]; have := j.2; omega) hs0 hs1
      have i2 : 4 * β * R ^ (n - 1) * uniV U s (ce w j) ≤ 4 * β * R ^ n * uniV U s (ce w j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hR (Nat.sub_le _ _)) (by positivity)) (uniV_nonneg hU _ _)
      rw [← hθ, ← abs_mul] at i1
      have := (abs_le.1 (i1.trans i2)).1
      linarith
    · simp only [ce_update]
    · have l := uniOp_lin ht0 x (a := fun _ => 0) (a' := fun _ => 0) (S := fun _ _ => (n : ℝ))
        (S' := S n) (φ := uniC (uniV U)) (φ' := uniC d)
        ⟨measurable_const, 0, fun _ _ => by simp⟩ ⟨measurable_const, 0, fun _ _ => by simp⟩
        ⟨measurable_const, |(n : ℝ)|, fun _ _ => le_rfl⟩
        (hSm n) (fun i j => uniC_BM (uniV_meas hU) hVb i j)
        (fun i j => uniC_BM hdm (b := fun _ => 2) hdb i j) (4 * β * R ^ n) θ
      rw [← uniV_hier hU x ht0 (ht1.trans hT1), ← hd n x t ht0 ht1] at l
      rw [← l]
      refine uniOp_congr ht0 x (fun w => by ring) (fun s w _ _ => by ring) (fun i j s w _ _ => ?_)
      unfold uniC
      ring
  rcases abs_cases (d r (cf x)) with ⟨h, _⟩ | ⟨h, _⟩
  · have := pos (-((K + 1 : ℕ) : ℝ)) (by rw [abs_neg, abs_of_pos hK0])
    rw [h]
    linarith
  · have := pos ((K + 1 : ℕ) : ℝ) (abs_of_pos hK0)
    rw [h]
    linarith
/-! the comparison argument -/
private lemma uni_core (r : ℝ) (L : Multiset ℝ) (h0 : 0 < r)
    (hr : r ≤ T) : d r L = 0 := by
  have hR0 : 0 < R := by linarith
  have main : ∀ (K : ℕ) (r : ℝ) (L : Multiset ℝ), 0 < r → r ≤ T →
      (K : ℝ) * |d r L| ≤ 4 * β * R ^ L.card * uniV U r L := by
    intro K
    induction K with
    | zero =>
      intro r L _ _
      have := uniV_nonneg hU r L
      simp only [Nat.cast_zero, zero_mul]
      positivity
    | succ K ihK =>
      have inner : ∀ (n : ℕ) (r : ℝ) (L : Multiset ℝ), L.card = n → 0 < r → r ≤ T →
          ((K + 1 : ℕ) : ℝ) * |d r L| ≤ 4 * β * R ^ n * uniV U r L := by
        intro n
        induction n with
        | zero =>
          exact uni_cmp_step hU hβ hR hT1 hT hdm hdb hSm hd hS K ihK 0
            (fun r L h _ _ => absurd h (by omega))
        | succ n ihn =>
          exact uni_cmp_step hU hβ hR hT1 hT hdm hdb hSm hd hS K ihK (n + 1)
            (fun r L h h1 h2 => ihn r L (by omega) h1 h2)
      exact fun r L h1 h2 => inner _ r L rfl h1 h2
  by_contra hne
  have hp : 0 < |d r L| := abs_pos.2 hne
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * β * R ^ L.card * uniV U r L / |d r L|)
  rw [div_lt_iff₀ hp] at hK
  exact absurd (main K r L h0 hr) (not_le.2 hK)
end
/-! numeric facts about the coefficients -/
private noncomputable def uniw (b : ℕ → ℝ) (R : ℝ) (k : ℕ) : ℝ :=
  if k = 1 then 0 else |b k| * (R ^ k / R)
private lemma uni_rad {b : ℕ → ℝ} {binf R : ℝ} (hR : 1 ≤ R)
    (h : satisfiesRadiusCondition b binf R) :
    ∃ Cs, HasSum (uniw b R) Cs ∧ Cs + |binf| ≤ -b 1 ∧ (binf = 0 ∨ R = 1) := by
  have hR0 : 0 < R := by linarith
  obtain ⟨h1, h2⟩ := h
  unfold clzSum at h1 h2
  have hw : ∀ k : ℕ, clzWeightFin R k = ENNReal.ofReal (R ^ k / R) := fun k => by
    unfold clzWeightFin
    split_ifs with hk
    · rw [hk, pow_zero, one_div]
    · congr 1
      rw [eq_div_iff hR0.ne', ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
  obtain ⟨h3, h4⟩ := ENNReal.add_ne_top.1 h1
  have hdis : binf = 0 ∨ R = 1 := by
    by_contra hc
    push Not at hc
    apply h4
    rw [ite_eq_right hc.2, ENNReal.mul_top]
    simpa using hc.1
  have h5 : (ENNReal.ofReal |binf| * (if R = 1 then 1 else ⊤)).toReal = |binf| := by
    rcases hdis with rfl | rfl
    · simp
    · simp
  rw [ENNReal.toReal_add h3 h4, h5] at h2
  refine ⟨_, ?_, le_neg_of_le_neg h2, hdis⟩
  have s1 := ENNReal.summable_toReal h3
  have s2 := s1.hasSum
  rw [← ENNReal.tsum_toReal_eq (fun k => ne_top_of_tsum_ne_top h3 k)] at s2
  have e : (fun k : {k : ℕ // k ≠ 1} => (ENNReal.ofReal |b ↑k| * clzWeightFin R ↑k).toReal) =
      uniw b R ∘ ((↑) : {k : ℕ // k ≠ 1} → ℕ) := by
    ext k
    simp only [Function.comp, uniw]
    rw [ite_eq_right k.2, hw, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      ENNReal.toReal_ofReal (by positivity)]
  rw [e] at s2
  refine (hasSum_subtype_iff_of_support_subset (s := {k : ℕ | k ≠ 1}) ?_).1 s2
  intro k hk h1
  apply hk
  simp only [uniw]
  rw [ite_eq_left h1]
private lemma uni_num {b : ℕ → ℝ} {binf R Cs σ A Di : ℝ} (hR : 1 ≤ R) (hC : HasSum (uniw b R) Cs)
    (hCs : Cs + |binf| ≤ -b 1) (hd : binf = 0 ∨ R = 1) {D : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hσ : HasSum (fun k => b k * D k) σ) (hDi : Tendsto D atTop (𝓝 Di))
    (hD : ∀ k, |D k| ≤ R ^ (k + (n - 1)) * A) :
    |σ + binf * Di + -b 1 * D 1| ≤ -b 1 * R ^ n * A := by
  have hR0 : 0 < R := by linarith
  have hA : 0 ≤ A := by
    have := (abs_nonneg _).trans (hD 0)
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have h1 := hσ.sub (hasSum_ite_eq 1 (b 1 * D 1))
  have h2 := hC.mul_right (R ^ n * A)
  have h3 : |σ - b 1 * D 1| ≤ Cs * (R ^ n * A) := by
    refine h1.norm_le_of_bounded h2 fun k => ?_
    simp only [uniw]
    split_ifs with hk
    · rw [hk, sub_self, norm_zero, zero_mul]
    · rw [sub_zero, Real.norm_eq_abs, abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hD k).trans (le_of_eq ?_)) (abs_nonneg _)
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_add, pow_succ]
      field_simp
  have h4 : |binf * Di| ≤ |binf| * (R ^ n * A) := by
    rcases hd with rfl | rfl
    · simp
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact le_of_tendsto hDi.abs (Eventually.of_forall fun k => by simpa using hD k)
  have h5 : |σ + binf * Di + -b 1 * D 1| ≤ |σ - b 1 * D 1| + |binf * Di| := by
    refine le_trans (le_of_eq ?_) (abs_add_le _ _)
    congr 1
    ring
  have h6 := mul_le_mul_of_nonneg_right hCs (by positivity : 0 ≤ R ^ n * A)
  linarith
private theorem drift_meas {b : ℕ → ℝ} (binf : ℝ) (_hsum : Summable b) :
    Measurable (drift b binf) := by
  have h : drift b binf = fun z => (∑' k, b k * z ^ k) + binf * (if z = 1 then 1 else 0) := rfl
  rw [h]
  exact (Measurable.tsum fun k => (measurable_id.pow_const k).const_mul (b k)).add
    ((Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const).const_mul _)
private theorem drift_bdd {b : ℕ → ℝ} (binf : ℝ) (hsum : Summable b) :
    ∀ z ∈ Icc (0 : ℝ) 1, |drift b binf z| ≤ (∑' k, |b k|) + |binf| := by
  intro z hz
  unfold drift driftSeries
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded hsum.abs.hasSum fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hz.1 k)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hz.1 hz.2)
  · rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    split_ifs <;> simp
/-! expansion of the drift under the expectation -/
section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
private lemma uni_int_le {X : Ω → ℝ} {C : ℝ} (hC : ∀ ω, |X ω| ≤ C) : |∫ ω, X ω ∂P| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := P) (f := X) (C := C)
    (ae_of_all _ fun ω => by simpa using hC ω)
  simpa using this
private lemma uni_exp {b : ℕ → ℝ} (binf : ℝ) (hsum : Summable b) {G v Q : Ω → ℝ} (hG : Measurable G)
    (hGb : ∀ ω, |G ω| ≤ 1) (hv : Measurable v) (hvm : ∀ ω, v ω ∈ Icc (0 : ℝ) 1) (hQ : Measurable Q)
    (hQb : ∀ ω, |Q ω| ≤ 1) :
    HasSum (fun k => b k * ∫ ω, G ω * (v ω ^ k * Q ω) ∂P)
      ((∫ ω, G ω * (drift b binf (v ω) * Q ω) ∂P) -
        binf * ∫ ω, G ω * ((if v ω = 1 then 1 else 0) * Q ω) ∂P) ∧
    Tendsto (fun k => ∫ ω, G ω * (v ω ^ k * Q ω) ∂P) atTop
      (𝓝 (∫ ω, G ω * ((if v ω = 1 then 1 else 0) * Q ω) ∂P)) := by
  have b1 : ∀ k ω, |G ω * (v ω ^ k * Q ω)| ≤ 1 := fun k ω => by
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (hvm ω).1 k)]
    exact uni_ml1 (hGb ω) (by positivity [(hvm ω).1])
      (uni_ml1 (pow_le_one₀ (hvm ω).1 (hvm ω).2) (abs_nonneg _) (hQb ω))
  have m1 : ∀ k, Measurable fun ω => G ω * (v ω ^ k * Q ω) := fun k =>
    hG.mul ((hv.pow_const k).mul hQ)
  have mi : Measurable fun ω => G ω * ((if v ω = 1 then 1 else 0) * Q ω) :=
    hG.mul ((Measurable.ite (hv (measurableSet_singleton 1)) measurable_const
      measurable_const).mul hQ)
  have bi : ∀ ω, |G ω * ((if v ω = 1 then 1 else 0) * Q ω)| ≤ 1 := fun ω => by
    split_ifs with h
    · simpa [h] using b1 0 ω
    · simp
  have ii : Integrable (fun ω => G ω * ((if v ω = 1 then 1 else 0) * Q ω)) P :=
    (integrable_const (1 : ℝ)).mono' mi.aestronglyMeasurable (ae_of_all _ bi)
  have i1 : ∀ k, Integrable (fun ω => G ω * (v ω ^ k * Q ω)) P := fun k =>
    (integrable_const (1 : ℝ)).mono' (m1 k).aestronglyMeasurable (ae_of_all _ (b1 k))
  constructor
  · have h := hasSum_integral_of_summable_integral_norm (μ := P)
      (F := fun k ω => b k * (G ω * (v ω ^ k * Q ω))) (fun k => (i1 k).const_mul _) (by
        refine hsum.abs.of_nonneg_of_le (fun k => integral_nonneg fun ω => norm_nonneg _)
          fun k => ?_
        refine (le_abs_self _).trans (uni_int_le fun ω => ?_)
        rw [abs_norm, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (b1 k ω))
    simp only [integral_const_mul] at h
    convert h using 1
    rw [← integral_const_mul, ← integral_sub ?_ (ii.const_mul _)]
    · congr 1
      ext ω
      have : ∑' k, b k * (G ω * (v ω ^ k * Q ω)) = G ω * (driftSeries b (v ω) * Q ω) := by
        unfold driftSeries
        rw [← tsum_mul_right, ← tsum_mul_left]
        exact tsum_congr fun k => by ring
      rw [this]
      unfold drift
      ring
    · refine (integrable_const ((∑' k, |b k|) + |binf|)).mono'
        (hG.mul (((drift_meas binf hsum).comp hv).mul hQ)).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have := drift_bdd binf hsum _ (hvm ω)
      calc |G ω| * (|drift b binf (v ω)| * |Q ω|) ≤ 1 * (|drift b binf (v ω)| * 1) := by
            gcongr
            exacts [hGb ω, hQb ω]
        _ ≤ _ := by linarith
  · refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun k => (m1 k).aestronglyMeasurable) (integrable_const _) (fun k => ae_of_all _ (b1 k))
      (ae_of_all _ fun ω => ?_)
    refine Tendsto.const_mul _ (Tendsto.mul_const _ ?_)
    split_ifs with h
    · exact tendsto_const_nhds.congr fun k : ℕ => by rw [h, one_pow]
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (hvm ω).1 (lt_of_le_of_ne (hvm ω).2 h)
end
/-! products of the field and assembly -/
section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {u : ℝ≥0 → ℝ → Ω → ℝ}
omit mΩ in
private lemma uni_prod_mem (hm : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1) (t : ℝ≥0) (L : Multiset ℝ)
    (ω : Ω) :
    (L.map (fun x => u t x ω)).prod ∈ Icc (0 : ℝ) 1 := by
  induction L using Multiset.induction with
  | empty => simp
  | cons a L ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact ⟨mul_nonneg (hm t a ω).1 ih.1, (mul_le_of_le_one_left ih.1 (hm t a ω).2).trans ih.2⟩
omit mΩ in
private lemma uni_prod_abs (hm : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1) (t : ℝ≥0) (L : Multiset ℝ)
    (ω : Ω) :
    |(L.map (fun x => u t x ω)).prod| ≤ 1 := by
  rw [abs_of_nonneg (uni_prod_mem hm t L ω).1]
  exact (uni_prod_mem hm t L ω).2
private lemma uni_prod_cf {n : ℕ} (f : ℝ → ℝ) (w : Fin n → ℝ) :
    ((cf w).map f).prod = ∏ i, f (w i) := by
  unfold cf
  rw [Multiset.map_map]
  rfl
private lemma uni_prod_meas (hu : ∀ t x, Measurable (u t x)) (t : ℝ≥0) (L : Multiset ℝ) :
    Measurable fun ω => (L.map (fun x => u t x ω)).prod := by
  obtain ⟨x, hx⟩ := exists_cf L
  rw [← hx]
  simp only [uni_prod_cf]
  exact Finset.measurable_prod _ fun i _ => hu t _
private lemma uni_mom_abs {G : Ω → ℝ} (hGb : ∀ ω, |G ω| ≤ 1) (hm : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1)
    (t : ℝ≥0) (L : Multiset ℝ) : |mom P G u t L| ≤ 1 :=
  uni_int_le fun ω => by
    rw [abs_mul]
    exact uni_ml1 (hGb ω) (abs_nonneg _) (uni_prod_abs hm t L ω)
omit [IsProbabilityMeasure P] in
private lemma uni_mom_rep {G : Ω → ℝ} (t : ℝ≥0) (k : ℕ) (x : ℝ) (L : Multiset ℝ) :
    mom P G u t (Multiset.replicate k x + L) =
      ∫ ω, G ω * (u t x ω ^ k * (L.map (fun x => u t x ω)).prod) ∂P := by
  unfold mom
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate]
/-- the drift source of the hierarchy -/
private noncomputable def uniS (P : Measure Ω) (G : Ω → ℝ) (B : ℝ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ)
    (s : ℝ≥0) (n : ℕ) (r : ℝ) (w : Fin n → ℝ) : ℝ :=
  ∑ i, ∫ ω, G ω * (B (u (s + r.toNNReal) (w i) ω) *
    ((ce w i).map (fun x => u (s + r.toNNReal) x ω)).prod) ∂P
private lemma uniS_BM {G : Ω → ℝ} (hG : Measurable G) (hGb : ∀ ω, |G ω| ≤ 1) {B : ℝ → ℝ}
    (hB : Measurable B) {C : ℝ} (hBb : ∀ z ∈ Icc (0 : ℝ) 1, |B z| ≤ C)
    (hu : Measurable (fun p : (ℝ≥0 × ℝ) × Ω => u p.1.1 p.1.2 p.2))
    (hm : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1) (s : ℝ≥0) (n : ℕ) : uniBM (uniS P G B u s n) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hBb 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨?_, ∑ _ : Fin n, C, fun r w => ?_⟩
  · refine Finset.measurable_sum _ fun i _ => ?_
    obtain ⟨m, φ, -, hφ⟩ := rep_ce_eq i 0
    simp only [Multiset.replicate_zero, zero_add] at hφ
    simp only [hφ, uni_prod_cf]
    have ht : Measurable fun q : (ℝ × (Fin n → ℝ)) × Ω => s + q.1.1.toNNReal :=
      measurable_const.add measurable_fst.fst.real_toNNReal
    have hux : ∀ i : Fin n, Measurable fun q : (ℝ × (Fin n → ℝ)) × Ω =>
        u (s + q.1.1.toNNReal) (q.1.2 i) q.2 := fun i =>
      hu.comp ((ht.prodMk ((measurable_pi_apply i).comp measurable_fst.snd)).prodMk measurable_snd)
    have : Measurable fun q : (ℝ × (Fin n → ℝ)) × Ω => G q.2 *
        (B (u (s + q.1.1.toNNReal) (q.1.2 i) q.2) *
        ∏ l, u (s + q.1.1.toNNReal) ((q.1.2 ∘ φ) l) q.2) :=
      (hG.comp measurable_snd).mul ((hB.comp (hux i)).mul
        (Finset.measurable_prod _ fun l _ => hux (φ l)))
    exact this.stronglyMeasurable.integral_prod_right'.measurable
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      uni_int_le fun ω => ?_)
    rw [abs_mul, abs_mul]
    calc |G ω| * (|B (u (s + r.toNNReal) (w i) ω)| * _) ≤ 1 * (C * 1) := by
          gcongr
          exacts [hGb ω, hBb _ (hm _ _ _), uni_prod_abs hm _ _ _]
      _ = C := by ring
end
section
variable {U : ℝ → Multiset ℝ → ℝ} {CU : ℝ} {b : ℕ → ℝ} {binf R : ℝ}
    {Ω₁ Ω₂ : Type*} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂] {f₁ f₂ : ℝ → ℝ}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {F₁ : Filtration ℝ≥0 m₁} {F₂ : Filtration ℝ≥0 m₂}
    {u₁ : ℝ≥0 → ℝ → Ω₁ → ℝ} {u₂ : ℝ≥0 → ℝ → Ω₂ → ℝ}
section
variable [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {Cs A : ℝ}
    (hsum : Summable b) (hR : 1 ≤ R) (hC : HasSum (uniw b R) Cs) (hCs : Cs + |binf| ≤ -b 1)
    (hd : binf = 0 ∨ R = 1) (hu₁ : ∀ t x, Measurable (u₁ t x)) (hu₂ : ∀ t x, Measurable (u₂ t x))
    (hm₁ : ∀ t x ω, u₁ t x ω ∈ Icc (0 : ℝ) 1) (hm₂ : ∀ t x ω, u₂ t x ω ∈ Icc (0 : ℝ) 1)
    {G₁ : Ω₁ → ℝ} {G₂ : Ω₂ → ℝ} (hG₁ : Measurable G₁) (hG₂ : Measurable G₂) (hb₁ : ∀ ω, |G₁ ω| ≤ 1)
    (hb₂ : ∀ ω, |G₂ ω| ≤ 1)
include hsum hR hC hCs hd hu₁ hu₂ hm₁ hm₂ hG₁ hG₂ hb₁ hb₂
private lemma uni_srcdiff (t : ℝ≥0) {n : ℕ} (w : Fin n → ℝ) (i : Fin n)
    (hA : ∀ k, |mom P₁ G₁ u₁ t (Multiset.replicate k (w i) + ce w i) -
      mom P₂ G₂ u₂ t (Multiset.replicate k (w i) + ce w i)| ≤ R ^ (k + (n - 1)) * A) :
    |((∫ ω, G₁ ω * (drift b binf (u₁ t (w i) ω) * ((ce w i).map (fun x => u₁ t x ω)).prod) ∂P₁) -
        ∫ ω, G₂ ω * (drift b binf (u₂ t (w i) ω) * ((ce w i).map (fun x => u₂ t x ω)).prod) ∂P₂) +
        -b 1 * (mom P₁ G₁ u₁ t (cf w) - mom P₂ G₂ u₂ t (cf w))| ≤ -b 1 * R ^ n * A := by
  simp only [uni_mom_rep] at hA
  obtain ⟨p1, p2⟩ := uni_exp (P := P₁) binf hsum hG₁ hb₁ (hu₁ t (w i))
    (hm₁ _ _) (uni_prod_meas hu₁ t (ce w i)) (uni_prod_abs hm₁ _ _)
  obtain ⟨q1, q2⟩ := uni_exp (P := P₂) binf hsum hG₂ hb₂ (hu₂ t (w i))
    (hm₂ _ _) (uni_prod_meas hu₂ t (ce w i)) (uni_prod_abs hm₂ _ _)
  have pq := p1.sub q1
  simp only [← mul_sub] at pq
  have N := uni_num hR hC hCs hd (Nat.succ_le_of_lt i.pos) pq (p2.sub q2) hA
  have c : cf w = Multiset.replicate 1 (w i) + ce w i := by
    rw [Multiset.replicate_one, Multiset.singleton_add, ← cf_eq_cons]
  rw [c, uni_mom_rep, uni_mom_rep]
  refine le_trans (le_of_eq ?_) N
  congr 1
  ring
private lemma uni_srcsum (s : ℝ≥0) (t : ℝ) {n : ℕ} (w : Fin n → ℝ)
    (hA : ∀ (i : Fin n) k, |mom P₁ G₁ u₁ (s + t.toNNReal) (Multiset.replicate k (w i) + ce w i) -
      mom P₂ G₂ u₂ (s + t.toNNReal) (Multiset.replicate k (w i) + ce w i)| ≤
        R ^ (k + (n - 1)) * A) :
    |(uniS P₁ G₁ (drift b binf) u₁ s n t w - uniS P₂ G₂ (drift b binf) u₂ s n t w) + n * -b 1 *
      (mom P₁ G₁ u₁ (s + t.toNNReal) (cf w) - mom P₂ G₂ u₂ (s + t.toNNReal) (cf w))| ≤
      n * -b 1 * R ^ n * A := by
  have hs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    uni_srcdiff hsum hR hC hCs hd hu₁ hu₂ hm₁ hm₂ hG₁ hG₂ hb₁ hb₂ (s + t.toNNReal) w i (hA i))
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  refine le_trans (le_of_eq ?_) (hs.trans (le_of_eq (by ring)))
  unfold uniS
  congr 1
  ring
end
private lemma uni_mom_op (hBm : Measurable (drift b binf)) {C : ℝ}
    (hBb : ∀ z ∈ Icc (0 : ℝ) 1, |drift b binf z| ≤ C) (h₁ : Sol (drift b binf) f₁ P₁ F₁ u₁)
        (s : ℝ≥0)
    (G₁ : Ω₁ → ℝ) (hG₁ : Measurable[F₁ s] G₁) (hb₁ : ∀ ω, |G₁ ω| ≤ 1) {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) : mom P₁ G₁ u₁ (s + t.toNNReal) (cf x) = uniOp t x
        (fun w => mom P₁ G₁ u₁ s (cf w)) (uniS P₁ G₁ (drift b binf) u₁ s n)
        (uniC fun r L => mom P₁ G₁ u₁ (s + r.toNNReal) L) := by
  have h := hier_of_sol hBm hBb h₁ s G₁ hG₁ hb₁ t n x t ht le_rfl
  simp only [Real.toNNReal_zero, add_zero] at h
  exact h
private lemma uni_mom_BM [IsProbabilityMeasure P₁] {G₁ : Ω₁ → ℝ} (hG₁ : Measurable G₁)
    (hb₁ : ∀ ω, |G₁ ω| ≤ 1) (hu₁ : ∀ t x, Measurable (u₁ t x))
    (hc : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => u₁ p.1 p.2 ω)
    (hm₁ : ∀ t x ω, u₁ t x ω ∈ Icc (0 : ℝ) 1) (s : ℝ≥0) (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => mom P₁ G₁ u₁ (s + p.1.toNNReal) (cf p.2)) ∧
    uniBM (n := n) (fun _ w => mom P₁ G₁ u₁ s (cf w)) := by
  have h := mom_meas (P := P₁) hG₁ (field_meas hu₁ hc) n
  have t0 : Measurable fun p : ℝ × (Fin n → ℝ) => p.1.toNNReal := measurable_fst.real_toNNReal
  have t1 : Measurable fun p : ℝ × (Fin n → ℝ) => s + p.1.toNNReal := t0.const_add s
  have t2 : Measurable fun p : ℝ × (Fin n → ℝ) => (s + p.1.toNNReal, p.2) :=
    t1.prodMk measurable_snd
  have t3 : Measurable fun p : ℝ × (Fin n → ℝ) => (s, p.2) := measurable_const.prodMk measurable_snd
  have h2 := h.comp t2
  have h3 := h.comp t3
  simp only [Function.comp_def] at h2 h3
  exact ⟨h2, h3, 1, fun _ w => uni_mom_abs hb₁ hm₁ s (cf w)⟩
private lemma uni_diff_op [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (hsum : Summable b)
    (h₁ : Sol (drift b binf) f₁ P₁ F₁ u₁) (h₂ : Sol (drift b binf) f₂ P₂ F₂ u₂)
    (hu₁ : ∀ t x, Measurable (u₁ t x)) (hu₂ : ∀ t x, Measurable (u₂ t x)) (s : ℝ≥0) (G₁ : Ω₁ → ℝ)
    (G₂ : Ω₂ → ℝ) (hG₁ : Measurable[F₁ s] G₁) (hG₂ : Measurable[F₂ s] G₂) (hb₁ : ∀ ω, |G₁ ω| ≤ 1)
    (hb₂ : ∀ ω, |G₂ ω| ≤ 1) (h0 : ∀ L, mom P₁ G₁ u₁ s L = mom P₂ G₂ u₂ s L) {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) :
    mom P₁ G₁ u₁ (s + t.toNNReal) (cf x) - mom P₂ G₂ u₂ (s + t.toNNReal) (cf x) =
      uniOp t x (fun _ => 0)
        (fun r w => uniS P₁ G₁ (drift b binf) u₁ s n r w - uniS P₂ G₂ (drift b binf) u₂ s n r w)
        (uniC fun r L => mom P₁ G₁ u₁ (s + r.toNNReal) L - mom P₂ G₂ u₂ (s + r.toNNReal) L) := by
  have hG₁' : Measurable G₁ := hG₁.mono (F₁.le s) le_rfl
  have hG₂' : Measurable G₂ := hG₂.mono (F₂.le s) le_rfl
  have hBm := drift_meas binf hsum
  have hBb := drift_bdd binf hsum
  have mm₁ := uni_mom_BM (P₁ := P₁) hG₁' hb₁ hu₁ h₁.cont h₁.mem s
  have mm₂ := uni_mom_BM (P₁ := P₂) hG₂' hb₂ hu₂ h₂.cont h₂.mem s
  have c₁ : ∀ i j : Fin n, uniBM (uniC (fun r L => mom P₁ G₁ u₁ (s + r.toNNReal) L) i j) :=
    fun i j =>
    uniC_BM (a := fun r L => mom P₁ G₁ u₁ (s + r.toNNReal) L) (fun n => (mm₁ n).1) (b := fun _ => 1)
      (fun r L => uni_mom_abs hb₁ h₁.mem (s + r.toNNReal) L) i j
  have c₂ : ∀ i j : Fin n, uniBM (uniC (fun r L => mom P₂ G₂ u₂ (s + r.toNNReal) L) i j) :=
    fun i j =>
    uniC_BM (a := fun r L => mom P₂ G₂ u₂ (s + r.toNNReal) L) (fun n => (mm₂ n).1) (b := fun _ => 1)
      (fun r L => uni_mom_abs hb₂ h₂.mem (s + r.toNNReal) L) i j
  have l := uniOp_lin ht x (mm₁ n).2 (mm₂ n).2
    (uniS_BM (P := P₁) hG₁' hb₁ hBm hBb (field_meas hu₁ h₁.cont) h₁.mem s n)
    (uniS_BM (P := P₂) hG₂' hb₂ hBm hBb (field_meas hu₂ h₂.cont) h₂.mem s n) c₁ c₂ 1 (-1)
  rw [← uni_mom_op hBm hBb h₁ s G₁ hG₁ hb₁ x ht, ← uni_mom_op hBm hBb h₂ s G₂ hG₂ hb₂ x ht] at l
  have e : ∀ a b : ℝ, a - b = 1 * a + -1 * b := fun a b => by ring
  rw [e, ← l]
  refine uniOp_congr ht x (fun w => ?_) (fun _ _ _ _ => by ring) (fun i j s w _ _ => ?_)
  · rw [h0]
    ring
  · unfold uniC
    ring
private lemma uni_step (hU : IsU U CU) (hsum : Summable b) (hR : 1 ≤ R)
    (hrad : satisfiesRadiusCondition b binf R) (h₁ : Sol (drift b binf) f₁ P₁ F₁ u₁)
    (h₂ : Sol (drift b binf) f₂ P₂ F₂ u₂) {T : ℝ} (hT1 : T ≤ 1)
    (hT : 2 * CU * Real.sqrt T * -b 1 ≤ 1 / 2) (s : ℝ≥0) (G₁ : Ω₁ → ℝ) (G₂ : Ω₂ → ℝ)
    (hG₁ : Measurable[F₁ s] G₁) (hG₂ : Measurable[F₂ s] G₂) (hb₁ : ∀ ω, |G₁ ω| ≤ 1)
    (hb₂ : ∀ ω, |G₂ ω| ≤ 1) (h0 : ∀ L, mom P₁ G₁ u₁ s L = mom P₂ G₂ u₂ s L) (r : ℝ≥0)
    (hr : (r : ℝ) ≤ T) (L : Multiset ℝ) : mom P₁ G₁ u₁ (s + r) L = mom P₂ G₂ u₂ (s + r) L := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [add_zero]
    exact h0 L
  have := h₁.prob
  have := h₂.prob
  obtain ⟨Cs, hCs, hCb, hdis⟩ := uni_rad hR hrad
  have hβ : 0 ≤ -b 1 := by
    have : 0 ≤ Cs := hCs.nonneg fun k => by
      unfold uniw
      split_ifs
      · exact le_rfl
      · positivity
    have := abs_nonneg binf
    linarith
  have hG₁' : Measurable G₁ := hG₁.mono (F₁.le s) le_rfl
  have hG₂' : Measurable G₂ := hG₂.mono (F₂.le s) le_rfl
  have hu₁ : ∀ t x, Measurable (u₁ t x) := fun t x => (h₁.adapted t x).mono (F₁.le t) le_rfl
  have hu₂ : ∀ t x, Measurable (u₂ t x) := fun t x => (h₂.adapted t x).mono (F₂.le t) le_rfl
  have hBm := drift_meas binf hsum
  have hBb := drift_bdd binf hsum
  have mm₁ := uni_mom_BM (P₁ := P₁) hG₁' hb₁ hu₁ h₁.cont h₁.mem s
  have mm₂ := uni_mom_BM (P₁ := P₂) hG₂' hb₂ hu₂ h₂.cont h₂.mem s
  have hS₁ := uniS_BM (P := P₁) hG₁' hb₁ hBm hBb (field_meas hu₁ h₁.cont) h₁.mem s
  have hS₂ := uniS_BM (P := P₂) hG₂' hb₂ hBm hBb (field_meas hu₂ h₂.cont) h₂.mem s
  have key := uni_core hU hβ hR hT1 hT
    (d := fun r L => mom P₁ G₁ u₁ (s + r.toNNReal) L - mom P₂ G₂ u₂ (s + r.toNNReal) L)
    (fun n => (mm₁ n).1.sub (mm₂ n).1)
    (fun r L => by
      have h1 := abs_le.1 (uni_mom_abs (P := P₁) hb₁ h₁.mem (s + r.toNNReal) L)
      have h2 := abs_le.1 (uni_mom_abs (P := P₂) hb₂ h₂.mem (s + r.toNNReal) L)
      exact abs_le.2 ⟨by linarith, by linarith⟩)
    (S := fun n r w =>
      uniS P₁ G₁ (drift b binf) u₁ s n r w - uniS P₂ G₂ (drift b binf) u₂ s n r w) (fun n => by
      have := (hS₁ n).lin (hS₂ n) 1 (-1)
      simpa only [one_mul, neg_mul, ← sub_eq_add_neg] using this)
    (fun n x t ht _ => uni_diff_op hsum h₁ h₂ hu₁ hu₂ s G₁ G₂ hG₁ hG₂ hb₁ hb₂ h0 x ht)
    (fun n t w A _ _ hA => uni_srcsum hsum hR hCs hCb hdis hu₁ hu₂ h₁.mem h₂.mem hG₁' hG₂' hb₁ hb₂
      s t w hA)
    r L (by positivity) hr
  simp only [Real.toNNReal_coe] at key
  exact sub_eq_zero.1 key
end
private theorem uni {U : ℝ → Multiset ℝ → ℝ} {CU : ℝ} (hU : IsU U CU) {b : ℕ → ℝ} {binf R : ℝ}
    (hsum : Summable b) (hR : 1 ≤ R) (hrad : satisfiesRadiusCondition b binf R)
    {Ω₁ Ω₂ : Type*} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂] {f₁ f₂ : ℝ → ℝ}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {F₁ : Filtration ℝ≥0 m₁} {F₂ : Filtration ℝ≥0 m₂}
    {u₁ : ℝ≥0 → ℝ → Ω₁ → ℝ} {u₂ : ℝ≥0 → ℝ → Ω₂ → ℝ} (h₁ : Sol (drift b binf) f₁ P₁ F₁ u₁)
    (h₂ : Sol (drift b binf) f₂ P₂ F₂ u₂) (s : ℝ≥0) (G₁ : Ω₁ → ℝ) (G₂ : Ω₂ → ℝ)
    (hG₁ : Measurable[F₁ s] G₁) (hG₂ : Measurable[F₂ s] G₂) (hb₁ : ∀ ω, |G₁ ω| ≤ 1)
    (hb₂ : ∀ ω, |G₂ ω| ≤ 1) (h0 : ∀ L, mom P₁ G₁ u₁ s L = mom P₂ G₂ u₂ s L) (r : ℝ≥0)
    (L : Multiset ℝ) :
    mom P₁ G₁ u₁ (s + r) L = mom P₂ G₂ u₂ (s + r) L := by
  obtain ⟨T, hT0, hT1, hT⟩ : ∃ T : ℝ≥0, 0 < T ∧ (T : ℝ) ≤ 1 ∧
      2 * CU * Real.sqrt T * -b 1 ≤ 1 / 2 := by
    have hc : Tendsto (fun T : ℝ≥0 => 2 * CU * Real.sqrt T * -b 1) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun T : ℝ≥0 => 2 * CU * Real.sqrt T * -b 1 := by fun_prop
      have := this.tendsto 0
      simp only [NNReal.coe_zero, Real.sqrt_zero, mul_zero, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have e1 := hc.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have e2 : ∀ᶠ T : ℝ≥0 in 𝓝[>] 0, T ≤ 1 :=
      nhdsWithin_le_nhds (eventually_le_nhds (by norm_num : (0 : ℝ≥0) < 1))
    obtain ⟨T, ⟨h1, h2⟩, h3⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
    exact ⟨T, h3, by exact_mod_cast h2, h1⟩
  have main : ∀ (m : ℕ) (r : ℝ≥0), r ≤ m * T → ∀ L,
      mom P₁ G₁ u₁ (s + r) L = mom P₂ G₂ u₂ (s + r) L := by
    intro m
    induction m with
    | zero =>
      intro r hr L
      have : r = 0 := le_antisymm (by simpa using hr) zero_le
      rw [this, add_zero]
      exact h0 L
    | succ m ih =>
      intro r hr L
      rcases le_total r (m * T) with h | h
      · exact ih r h L
      · obtain ⟨c, rfl⟩ := exists_add_of_le h
        have hc : c ≤ T := by
          push_cast at hr
          rw [add_mul, one_mul] at hr
          exact le_of_add_le_add_left hr
        rw [← add_assoc]
        have l : s ≤ s + m * T := le_self_add
        exact uni_step hU hsum hR hrad h₁ h₂ hT1 hT (s + m * T) G₁ G₂ (hG₁.mono (F₁.mono l) le_rfl)
          (hG₂.mono (F₂.mono l) le_rfl) hb₁ hb₂ (ih _ le_rfl) c (by exact_mod_cast hc) L
  obtain ⟨m, hm⟩ := exists_nat_ge (r / T)
  exact main m r (by rwa [div_le_iff₀ hT0] at hm) L

/-! ### The canonical white noise -/

private instance wno_prob : IsProbabilityMeasure gI := by unfold gI; infer_instance

private lemma wno_law (k : ℕ) : HasLaw (fun ω : ℕ → ℝ => ω k) (gaussianReal 0 1) gI := by
  refine ⟨(measurable_pi_apply k).aemeasurable, ?_⟩
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) k).map_eq

private lemma wno_indep : iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) => ω k) gI :=
  iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ x => x)
    (fun _ => measurable_id)

private lemma wno_memLp (k : ℕ) : MemLp (fun ω : ℕ → ℝ => ω k) 2 gI :=
  (wno_law k).hasGaussianLaw.memLp_two

/-- the coordinates as elements of `L²` -/
private noncomputable def wno_xi (k : ℕ) : Lp ℝ 2 gI := (wno_memLp k).toLp _

private lemma wno_mean (k : ℕ) : ∫ ω : ℕ → ℝ, ω k ∂gI = 0 := by
  rw [(wno_law k).integral_eq, integral_id_gaussianReal]

private lemma wno_inner (f g : Lp ℝ 2 gI) : inner ℝ f g = ∫ ω, f ω * g ω ∂gI := by
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp [mul_comm])

private lemma wno_orth : Orthonormal ℝ wno_xi := by
  have key : ∀ i j, inner ℝ (wno_xi i) (wno_xi j) = ∫ ω : ℕ → ℝ, ω i * ω j ∂gI := by
    intro i j
    rw [wno_inner]
    refine integral_congr_ae ?_
    filter_upwards [(wno_memLp i).coeFn_toLp, (wno_memLp j).coeFn_toLp] with ω hi hj
    exact congrArg₂ (· * ·) hi hj
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have h : inner ℝ (wno_xi i) (wno_xi i) = 1 := by
      rw [key]
      have h1 := variance_eq_sub (wno_memLp i)
      rw [wno_mean, (wno_law i).variance_eq, variance_id_gaussianReal] at h1
      simpa [pow_two] using h1.symm
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (wno_xi i)]
  · change inner ℝ (wno_xi i) (wno_xi j) = 0
    rw [key, (wno_indep.indepFun hij).integral_fun_mul_eq_mul_integral
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable,
      wno_mean, zero_mul]

private lemma wno_countable {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ)))) :
    Countable ι := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have hd := TopologicalSpace.denseRange_denseSeq (Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
  have h : ∀ i, ∃ n, dist (b i) (TopologicalSpace.denseSeq _ n) < 1 / 2 := fun i =>
    hd.exists_dist_lt (b i) (by norm_num)
  choose n hn using h
  refine Function.Injective.countable (f := n) fun i j hij => by_contra fun hne => ?_
  have h1 : dist (b i) (b j) < 1 := by
    have h2 := hn j
    rw [← hij] at h2
    linarith [dist_triangle_right (b i) (b j) (TopologicalSpace.denseSeq _ (n i)), hn i]
  have h3 : ‖b i - b j‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hne]
    norm_num
  rw [dist_eq_norm] at h1
  nlinarith [norm_nonneg (b i - b j)]

/-- centred Gaussian elements of `L²` -/
private def wno_G : Set (Lp ℝ 2 gI) :=
  {f | (∀ t : ℝ, ∫ ω, Complex.exp (t * f ω * Complex.I) ∂gI =
    Complex.exp (-(t ^ 2 * ‖f‖ ^ 2 / 2 : ℝ))) ∧ ∫ ω, f ω ∂gI = 0}

private lemma wno_int (f : Lp ℝ 2 gI) : ∫ ω, f ω ∂gI =
    inner ℝ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top gI _) (1 : ℝ)) f := by
  rw [L2.inner_indicatorConstLp_one, setIntegral_univ]

private lemma wno_cont_int : Continuous fun f : Lp ℝ 2 gI => ∫ ω, f ω ∂gI := by
  simp only [wno_int]
  fun_prop

private lemma wno_int_abs (f : Lp ℝ 2 gI) : ∫ ω, |f ω| ∂gI ≤ ‖f‖ := by
  have h1 : ∫ ω, |f ω| ∂gI = ∫ ω, (|f| : Lp ℝ 2 gI) ω ∂gI := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_abs f] with ω hω
    exact hω.symm
  rw [h1, wno_int]
  refine (real_inner_le_norm _ _).trans ?_
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_abs_eq_norm]
  simp

private lemma wno_cont_char (t : ℝ) :
    Continuous fun f : Lp ℝ 2 gI => ∫ ω, Complex.exp (t * f ω * Complex.I) ∂gI := by
  have hi : ∀ f : Lp ℝ 2 gI, Integrable (fun ω => Complex.exp (t * f ω * Complex.I)) gI := by
    intro f
    refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun ω => ?_)
    · have := (Lp.stronglyMeasurable f).measurable
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  refine (LipschitzWith.of_dist_le_mul (K := ‖t‖₊) fun f g => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (hi f) (hi g)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (wno_int_abs (f - g)) (norm_nonneg t))
  rw [← integral_const_mul]
  refine integral_mono_ae ((hi f).sub (hi g)).norm
    (((Lp.memLp (f - g)).integrable (by norm_num)).abs.const_mul _) ?_
  filter_upwards [Lp.coeFn_sub f g] with ω hω
  have h1 : Complex.exp (t * f ω * Complex.I) - Complex.exp (t * g ω * Complex.I) =
      Complex.exp ((t * g ω : ℝ) * Complex.I) *
        (Complex.exp (Complex.I * (t * (f ω - g ω) : ℝ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    push_cast
    ring_nf
  simp only [Pi.sub_apply, h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hω]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [norm_mul, Real.norm_eq_abs (f ω - g ω), coe_nnNorm]

private lemma wno_closed : IsClosed wno_G := by
  refine IsClosed.inter (s₁ := {f | _}) (s₂ := {f | _}) ?_ ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun t => isClosed_eq (wno_cont_char t) (by fun_prop)
  · exact isClosed_eq wno_cont_int continuous_const

private lemma wno_G_law {f : Lp ℝ 2 gI} (hf : f ∈ wno_G) : HasGaussianLaw f gI := by
  have hm : AEMeasurable f gI := (Lp.stronglyMeasurable f).measurable.aemeasurable
  have : IsProbabilityMeasure (gI.map f) :=
    (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  have h : gI.map f = gaussianReal 0 (‖f‖₊ ^ 2) := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_apply_real, charFun_gaussianReal, integral_map hm (by fun_prop), hf.1 t]
    congr 1
    push_cast
    ring
  refine ⟨hm, ?_⟩
  rw [h]
  infer_instance

private lemma wno_law_G {f : Lp ℝ 2 gI} (hf : HasGaussianLaw f gI) (h0 : ∫ ω, f ω ∂gI = 0) :
    f ∈ wno_G := by
  refine ⟨fun t => ?_, h0⟩
  have hm : AEMeasurable f gI := (Lp.stronglyMeasurable f).measurable.aemeasurable
  have hv : Var[f; gI] = ‖f‖ ^ 2 := by
    rw [variance_eq_sub (Lp.memLp f), h0, ← real_inner_self_eq_norm_sq, wno_inner]
    simp [pow_two]
  have h := congrArg (fun μ => charFun μ t) hf.map_eq_gaussianReal
  change charFun (gI.map f) t = charFun (gaussianReal _ _) t at h
  rw [charFun_gaussianReal, charFun_apply_real, integral_map hm (by fun_prop), h0, hv] at h
  rw [h]
  congr 1
  simp only [Real.coe_toNNReal _ (sq_nonneg ‖f‖)]
  push_cast
  ring

private lemma wno_span {f : Lp ℝ 2 gI} (hf : f ∈ Submodule.span ℝ (Set.range wno_xi)) :
    f ∈ wno_G := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
  have h1 : (fun ω : ℕ → ℝ => ∑ i : c.support, c i * ω i) =ᵐ[gI]
      (c.sum fun i a => a • wno_xi i : Lp ℝ 2 gI) := by
    rw [Finsupp.sum, ← Finset.sum_coe_sort c.support fun i => c i • wno_xi i]
    refine EventuallyEq.symm ((Lp.coeFn_fun_finsetSum _ _).trans ?_)
    have h2 : ∀ᵐ ω ∂gI, ∀ i : c.support, (c i • wno_xi i : Lp ℝ 2 gI) ω = c i * ω i := by
      refine ae_all_iff.2 fun i => ?_
      filter_upwards [Lp.coeFn_smul (c i) (wno_xi i), (wno_memLp i).coeFn_toLp] with ω h3 h4
      rw [h3, Pi.smul_apply, smul_eq_mul]
      exact congrArg _ h4
    filter_upwards [h2] with ω hω
    exact Finset.sum_congr rfl fun i _ => hω i
  refine wno_law_G (HasGaussianLaw.congr ?_ h1) ?_
  · refine iIndepFun.hasGaussianLaw_fun_sum (X := fun (i : c.support) (ω : ℕ → ℝ) => c i * ω i)
      (fun i => ?_) ?_
    · exact (wno_law i).hasGaussianLaw.fun_smul (c i)
    · exact (wno_indep.precomp Subtype.val_injective).comp
        (fun (i : c.support) (x : ℝ) => c i * x)
        fun i => measurable_const_mul (c i)
  · rw [← integral_congr_ae h1, integral_finsetSum]
    · simp [integral_const_mul, wno_mean]
    · exact fun i _ => ((wno_memLp i).integrable (by norm_num)).const_mul _

private lemma wno_iso : ∃ T : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) →ₗᵢ[ℝ] Lp ℝ 2 gI,
    ∀ g, T g ∈ wno_G := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
  have := wno_countable b
  obtain ⟨e, he⟩ := exists_injective_nat s
  have ho := (wno_orth.comp e he).orthogonalFamily
  refine ⟨ho.linearIsometry.comp b.repr.toLinearIsometry, fun g => ?_⟩
  have h := ho.hasSum_linearIsometry (b.repr g)
  refine wno_closed.mem_of_tendsto h (Eventually.of_forall fun u => wno_span ?_)
  refine Submodule.sum_mem _ fun i _ => ?_
  simp only [LinearIsometry.toSpanSingleton_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e i, rfl⟩)

open Classical in
private lemma wno_v : ∃ v : Set (ℝ × ℝ) → Lp ℝ 2 gI,
    (∀ {ι : Type} [Fintype ι] (c : ι → ℝ) (A : ι → Set (ℝ × ℝ)), ∑ i, c i • v (A i) ∈ wno_G) ∧
    ∀ A B, IsAdmissible A → IsAdmissible B → inner ℝ (v A) (v B) = (volume (A ∩ B)).toReal := by
  obtain ⟨T, hT⟩ := wno_iso
  refine ⟨fun A => T (if hA : IsAdmissible A then indicatorConstLp 2 hA.1 hA.2.ne 1 else 0),
    fun c A => ?_, fun A B hA hB => ?_⟩
  · simp only [← map_smul, ← map_sum]
    exact hT _
  · rw [T.inner_map_map, dite_eq_left hA, dite_eq_left hB]
    exact L2.real_inner_indicatorConstLp_one_indicatorConstLp_one _ _ _ _

private lemma wno_joint {ι : Type} [Fintype ι] (v : ι → Lp ℝ 2 gI)
    (h : ∀ c : ι → ℝ, ∑ i, c i • v i ∈ wno_G) : HasGaussianLaw (fun ω i => v i ω) gI := by
  classical
  have hm : AEMeasurable (fun ω i => v i ω) gI :=
    (Measurable.of_eval fun i => (Lp.stronglyMeasurable (v i)).measurable).aemeasurable
  refine ⟨hm, isGaussian_of_isGaussian_map fun L => ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hm]
  refine ((wno_G_law (h fun i => L (Pi.single i 1))).congr ?_).isGaussian_map
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have h2 : ∀ᵐ ω ∂gI, ∀ i, (L (Pi.single i 1) • v i : Lp ℝ 2 gI) ω =
      L (Pi.single i 1) * v i ω := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [Lp.coeFn_smul (L (Pi.single i 1)) (v i)] with ω hω
    simpa using hω
  filter_upwards [h2] with ω hω
  simp only [hω, Function.comp_apply]
  rw [← L.coe_coe, LinearMap.pi_apply_eq_sum_univ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  congr 3
  ext j
  simp [Pi.single_apply, eq_comm]

private theorem exists_wn : ∃ w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ, IsWN w := by
  obtain ⟨v, hv, hc⟩ := wno_v
  refine ⟨fun A => v A, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun A _ => (Lp.stronglyMeasurable _).measurable
  · exact ⟨fun I => wno_joint (fun i : I => v i.1.1) fun c => hv c _⟩
  · exact fun A _ => Lp.memLp _
  · intro A _
    simpa using (hv (fun _ : Unit => 1) fun _ => A).2
  · intro A B hA hB
    rw [← hc A B hA hB, wno_inner]
    have h : Integrable (⇑(v A) * ⇑(v B)) gI :=
      MemLp.integrable_mul (Lp.memLp (v A)) (Lp.memLp (v B))
    exact ⟨h, rfl⟩

/-! ### The filtration of the noise -/

private lemma sa_clip_meas (a : ℝ) : Measurable (clip a) := by
  unfold clip; fun_prop

private lemma sa_clip_neg {a : ℝ} (ha : 0 ≤ a) (z : ℝ) : clip a (-z) = -clip a z := by
  unfold clip
  rcases le_total a z with h | h <;> rcases le_total (-a) z with h' | h' <;>
    simp only [min_def, max_def] <;> split_ifs <;> linarith

private lemma sa_clip_abs {a : ℝ} (ha : 0 ≤ a) (z : ℝ) : |clip a z| ≤ |z| := by
  unfold clip
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (le_max_of_le_right (le_min ha h))]
    exact max_le (by linarith) (min_le_right _ _)
  · rw [abs_of_nonpos h, min_eq_right (h.trans ha), abs_of_nonpos (max_le (by linarith) h)]
    exact neg_le_neg (le_max_right _ _)

private lemma sa_clip_le {a : ℝ} (ha : 0 ≤ a) (z : ℝ) : |clip a z| ≤ a := by
  unfold clip
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma sa_phi_abs {a : ℝ} (ha : 0 ≤ a) (z : ℝ) : |z - clip a z| ≤ 2 * |z| := by
  have h1 := abs_sub z (clip a z)
  have h2 := sa_clip_abs ha z
  linarith

private lemma sa_odd (v : ℝ≥0) {g : ℝ → ℝ} (hg : ∀ z, g (-z) = -g z) (hm : Measurable g) :
    ∫ z, g z ∂(gaussianReal 0 v) = 0 := by
  have h : (gaussianReal 0 v).map (fun x => -x) = gaussianReal 0 v := by
    rw [gaussianReal_map_neg, neg_zero]
  have h2 : ∫ z, g z ∂(gaussianReal 0 v) = ∫ z, g (-z) ∂(gaussianReal 0 v) := by
    conv_lhs => rw [← h]
    exact integral_map (by fun_prop) hm.aestronglyMeasurable
  simp only [hg, integral_neg] at h2
  linarith

private lemma sa_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ ω, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ h)

private lemma sa_mgf (v : ℝ≥0) {l : ℝ} (hl : 0 ≤ l) (a : ℝ) :
    ∫ z, Real.exp (a * clip l z - a ^ 2 * v / 2) ∂(gaussianReal 0 v) ≤ 1 := by
  have hb : ∀ (c z : ℝ), |c * clip l z| ≤ |c| * l := fun c z => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (sa_clip_le hl z) (abs_nonneg _)
  have hi : ∀ c : ℝ, Integrable (fun z => Real.exp (c * clip l z)) (gaussianReal 0 v) := fun c =>
    sa_bdd (((sa_clip_meas l).const_mul c).exp) (Real.exp (|c| * l)) fun z => by
      rw [Real.abs_exp]; exact Real.exp_le_exp.2 ((le_abs_self _).trans (hb c z))
  have hE : ∀ c : ℝ, Integrable (fun z => Real.exp (c * z)) (gaussianReal 0 v) :=
    fun c => integrable_exp_mul_gaussianReal c
  have hM : ∀ c : ℝ, ∫ z, Real.exp (c * z) ∂(gaussianReal 0 v) = Real.exp (v * c ^ 2 / 2) :=
    fun c => by
      have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) c
      simpa [mgf] using h
  have hs : ∫ z, Real.sinh (a * clip l z) ∂(gaussianReal 0 v) = 0 :=
    sa_odd v (fun z => by rw [sa_clip_neg hl, mul_neg, Real.sinh_neg])
      (Real.continuous_sinh.measurable.comp ((sa_clip_meas l).const_mul a))
  have e1 : ∀ z, Real.exp (a * clip l z) = Real.cosh (a * clip l z) + Real.sinh (a * clip l z) :=
    fun z => (Real.cosh_add_sinh _).symm
  have ic : Integrable (fun z => Real.cosh (a * clip l z)) (gaussianReal 0 v) := by
    have := ((hi a).add (hi (-a))).div_const 2
    refine this.congr (ae_of_all _ fun z => ?_)
    simp [Real.cosh_eq]
  have is : Integrable (fun z => Real.sinh (a * clip l z)) (gaussianReal 0 v) := by
    have := ((hi a).sub (hi (-a))).div_const 2
    refine this.congr (ae_of_all _ fun z => ?_)
    simp [Real.sinh_eq]
  have iC : Integrable (fun z => Real.cosh (a * z)) (gaussianReal 0 v) := by
    have := ((hE a).add (hE (-a))).div_const 2
    refine this.congr (ae_of_all _ fun z => ?_)
    simp [Real.cosh_eq]
  have h1 : ∫ z, Real.exp (a * clip l z) ∂(gaussianReal 0 v) ≤ Real.exp (v * a ^ 2 / 2) := by
    calc ∫ z, Real.exp (a * clip l z) ∂(gaussianReal 0 v)
        = ∫ z, Real.cosh (a * clip l z) ∂(gaussianReal 0 v) := by
          simp_rw [e1]; rw [integral_add ic is, hs, add_zero]
      _ ≤ ∫ z, Real.cosh (a * z) ∂(gaussianReal 0 v) := by
          refine integral_mono ic iC fun z => ?_
          refine Real.cosh_le_cosh.2 ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (sa_clip_abs hl z) (abs_nonneg _)
      _ = Real.exp (v * a ^ 2 / 2) := by
          simp_rw [Real.cosh_eq, ← neg_mul]
          rw [integral_div, integral_add (hE a) (hE (-a)), hM, hM]
          rw [neg_sq]; ring
  simp_rw [sub_eq_add_neg, Real.exp_add]
  rw [integral_mul_const]
  calc _ ≤ Real.exp (v * a ^ 2 / 2) * Real.exp (-(a ^ 2 * v / 2)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

section abs
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- one step of the exponential supermartingale -/
private lemma sa_step (v : ℝ≥0) {l : ℝ} (hl : 0 ≤ l) {U a Y : Ω → ℝ} (hU : Measurable U)
    (ha : Measurable a) (hY : Measurable Y) (hU0 : ∀ ω, 0 ≤ U ω) (B : ℝ) (hUB : ∀ ω, U ω ≤ B)
    (A : ℝ) (haA : ∀ ω, |a ω| ≤ A) (hi : IndepFun (fun ω => (U ω, a ω)) Y P)
    (hlaw : P.map Y = gaussianReal 0 v) :
    ∫ ω, U ω * Real.exp (a ω * clip l (Y ω) - a ω ^ 2 * v / 2) ∂P ≤ ∫ ω, U ω ∂P := by
  have hUa : Measurable fun ω => (U ω, a ω) := hU.prodMk ha
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hUa.aemeasurable hY.aemeasurable).1 hi
  let g : (ℝ × ℝ) × ℝ → ℝ := fun q => q.1.1 * Real.exp (q.1.2 * clip l q.2 - q.1.2 ^ 2 * v / 2)
  have hg : Measurable g := by
    have := sa_clip_meas l
    fun_prop
  have hbd : ∀ ω, |g ((U ω, a ω), Y ω)| ≤ B * Real.exp (A * l) := fun ω => by
    have h1 : a ω * clip l (Y ω) ≤ A * l := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (haA ω) (sa_clip_le hl _) (abs_nonneg _) ((abs_nonneg _).trans (haA ω))
    have h2 : 0 ≤ a ω ^ 2 * v / 2 := by positivity
    rw [abs_of_nonneg (mul_nonneg (hU0 ω) (Real.exp_pos _).le)]
    exact mul_le_mul (hUB ω) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
      ((hU0 ω).trans (hUB ω))
  have hgi : Integrable g (P.map fun ω => ((U ω, a ω), Y ω)) :=
    (integrable_map_measure hg.aestronglyMeasurable (hUa.prodMk hY).aemeasurable).2
      (sa_bdd (hg.comp (hUa.prodMk hY)) _ hbd)
  have e1 : ∫ ω, U ω * Real.exp (a ω * clip l (Y ω) - a ω ^ 2 * v / 2) ∂P =
      ∫ q, g q ∂(P.map fun ω => ((U ω, a ω), Y ω)) :=
    (integral_map (hUa.prodMk hY).aemeasurable hg.aestronglyMeasurable).symm
  have : IsProbabilityMeasure (P.map fun ω => (U ω, a ω)) :=
    (Measure.isProbabilityMeasure_map_iff hUa.aemeasurable).2 inferInstance
  have hU' : Integrable (fun x : ℝ × ℝ => x.1) (P.map fun ω => (U ω, a ω)) :=
    (integrable_map_measure measurable_fst.aestronglyMeasurable hUa.aemeasurable).2
      (sa_bdd hU B fun ω => by simpa [abs_of_nonneg (hU0 ω)] using hUB ω)
  rw [hmap, hlaw] at hgi
  rw [e1, hmap, hlaw, integral_prod _ hgi]
  have e2 : ∫ ω, U ω ∂P = ∫ x : ℝ × ℝ, x.1 ∂(P.map fun ω => (U ω, a ω)) :=
    (integral_map hUa.aemeasurable measurable_fst.aestronglyMeasurable).symm
  rw [e2]
  refine integral_mono_ae hgi.integral_prod_left hU' ?_
  have h0 : ∀ᵐ x ∂(P.map fun ω => (U ω, a ω)), (0 : ℝ) ≤ x.1 :=
    (ae_map_iff hUa.aemeasurable (measurableSet_le measurable_const measurable_fst)).2
      (ae_of_all _ hU0)
  filter_upwards [h0] with x hx
  simp only [g]
  rw [integral_const_mul]
  exact mul_le_of_le_one_right hx (sa_mgf v hl x.2)

variable {ι : Type*} [LinearOrder ι] {G : ι → MeasurableSpace Ω} {a Y : ι → Ω → ℝ} {A : ℝ}
  {v : ℝ≥0} {l : ℝ}

private lemma sa_exp (hl : 0 ≤ l) (hG : ∀ i, G i ≤ mΩ) (ha : ∀ i j, i ≤ j → Measurable[G j] (a i))
    (haA : ∀ i ω, |a i ω| ≤ A) (hY : ∀ i j, i < j → Measurable[G j] (Y i))
    (hYm : ∀ i, Measurable (Y i))
    (hi : ∀ i, Indep (MeasurableSpace.comap (Y i) inferInstance) (G i) P)
    (hlaw : ∀ i, P.map (Y i) = gaussianReal 0 v) (s : Finset ι) :
    ∫ ω, Real.exp (∑ i ∈ s, (a i ω * clip l (Y i ω) - a i ω ^ 2 * v / 2)) ∂P ≤ 1 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert j s hj ih =>
    refine le_trans ?_ ih
    have hnot : j ∉ s := fun h => lt_irrefl _ (hj j h)
    have hUG : Measurable[G j] fun ω =>
        Real.exp (∑ i ∈ s, (a i ω * clip l (Y i ω) - a i ω ^ 2 * v / 2)) := by
      refine Real.measurable_exp.comp (Finset.measurable_sum _ fun i his => ?_)
      have h1 := ha i j (hj i his).le
      have h2 := (sa_clip_meas l).comp (hY i j (hj i his))
      exact (h1.mul h2).sub (((h1.pow_const 2).mul_const _).div_const _)
    have hB : ∀ ω, Real.exp (∑ i ∈ s, (a i ω * clip l (Y i ω) - a i ω ^ 2 * v / 2)) ≤
        Real.exp (∑ i ∈ s, A * l) := fun ω => by
      refine Real.exp_le_exp.2 (Finset.sum_le_sum fun i _ => ?_)
      have h1 : a i ω * clip l (Y i ω) ≤ A * l := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (haA i ω) (sa_clip_le hl _) (abs_nonneg _)
          ((abs_nonneg _).trans (haA i ω))
      have h2 : 0 ≤ a i ω ^ 2 * v / 2 := by positivity
      linarith
    have hind : IndepFun (fun ω => (Real.exp (∑ i ∈ s, (a i ω * clip l (Y i ω) -
        a i ω ^ 2 * v / 2)), a j ω)) (Y j) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left (hi j).symm (hUG.prodMk (ha j j le_rfl)).comap_le
    have := sa_step v hl (hUG.mono (hG j) le_rfl) ((ha j j le_rfl).mono (hG j) le_rfl) (hYm j)
      (fun ω => (Real.exp_pos _).le) _ hB A (haA j) hind (hlaw j)
    refine le_trans (le_of_eq ?_) this
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    rw [Finset.sum_insert hnot, add_comm, Real.exp_add]

private lemma sa_exp' (hl : 0 ≤ l) (hG : ∀ i, G i ≤ mΩ) (ha : ∀ i j, i ≤ j → Measurable[G j] (a i))
    (haA : ∀ i ω, |a i ω| ≤ A) (hY : ∀ i j, i < j → Measurable[G j] (Y i))
    (hYm : ∀ i, Measurable (Y i))
    (hi : ∀ i, Indep (MeasurableSpace.comap (Y i) inferInstance) (G i) P)
    (hlaw : ∀ i, P.map (Y i) = gaussianReal 0 v) (s : Finset ι) (V : ℝ)
    (hV : ∀ ω, ∑ i ∈ s, a i ω ^ 2 * v ≤ V) :
    Integrable (fun ω => Real.exp (∑ i ∈ s, a i ω * clip l (Y i ω))) P ∧
      ∫ ω, Real.exp (∑ i ∈ s, a i ω * clip l (Y i ω)) ∂P ≤ Real.exp (V / 2) := by
  have ham : ∀ i, Measurable (a i) := fun i => (ha i i le_rfl).mono (hG i) le_rfl
  have hc : ∀ i, Measurable fun ω => clip l (Y i ω) := fun i => (sa_clip_meas l).comp (hYm i)
  have h1 : ∀ i ω, a i ω * clip l (Y i ω) ≤ A * l := fun i ω => by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (haA i ω) (sa_clip_le hl _) (abs_nonneg _) ((abs_nonneg _).trans (haA i ω))
  have I1 : Integrable (fun ω => Real.exp (∑ i ∈ s, a i ω * clip l (Y i ω))) P := by
    refine sa_bdd (by fun_prop) (Real.exp (∑ i ∈ s, A * l)) fun ω => ?_
    rw [Real.abs_exp]
    exact Real.exp_le_exp.2 (Finset.sum_le_sum fun i _ => h1 i ω)
  have I2 : Integrable (fun ω => Real.exp (∑ i ∈ s,
      (a i ω * clip l (Y i ω) - a i ω ^ 2 * v / 2))) P := by
    refine sa_bdd (by fun_prop) (Real.exp (∑ i ∈ s, A * l)) fun ω => ?_
    rw [Real.abs_exp]
    refine Real.exp_le_exp.2 (Finset.sum_le_sum fun i _ => ?_)
    have h2 : 0 ≤ a i ω ^ 2 * v / 2 := by positivity
    linarith [h1 i ω]
  refine ⟨I1, ?_⟩
  calc _ ≤ ∫ ω, Real.exp (V / 2) * Real.exp (∑ i ∈ s,
        (a i ω * clip l (Y i ω) - a i ω ^ 2 * v / 2)) ∂P := by
        refine integral_mono I1 (I2.const_mul _) fun ω => ?_
        simp only
        rw [← Real.exp_add, Finset.sum_sub_distrib, ← Finset.sum_div]
        exact Real.exp_le_exp.2 (by linarith [hV ω])
    _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (sa_exp hl hG ha haA hY hYm hi hlaw s)

omit [IsProbabilityMeasure P] in
private lemma sa_orth (hl : 0 ≤ l) (hG : ∀ i, G i ≤ mΩ) (ha : ∀ i j, i ≤ j → Measurable[G j] (a i))
    (haA : ∀ i ω, |a i ω| ≤ A) (hY : ∀ i j, i < j → Measurable[G j] (Y i))
    (hYm : ∀ i, Measurable (Y i))
    (hi : ∀ i, Indep (MeasurableSpace.comap (Y i) inferInstance) (G i) P)
    (hlaw : ∀ i, P.map (Y i) = gaussianReal 0 v) (s : Finset ι) :
    ∫ ω, (∑ i ∈ s, a i ω * (Y i ω - clip l (Y i ω))) ^ 2 ∂P =
      (∑ i ∈ s, ∫ ω, a i ω ^ 2 ∂P) * ∫ z, (z - clip l z) ^ 2 ∂(gaussianReal 0 v) := by
  have hφ : Measurable fun z => z - clip l z := measurable_id.sub (sa_clip_meas l)
  have hφY : ∀ i, Measurable fun ω => Y i ω - clip l (Y i ω) := fun i => hφ.comp (hYm i)
  have hYL : ∀ i, MemLp (Y i) 2 P := fun i => by
    have h : MemLp id 2 (P.map (Y i)) := by rw [hlaw i]; exact memLp_id_gaussianReal 2
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hYm i).aemeasurable).1 h
  have hφL : ∀ i, MemLp (fun ω => Y i ω - clip l (Y i ω)) 2 P := fun i =>
    (hYL i).of_le_mul (c := 2) (hφY i).aestronglyMeasurable
      (ae_of_all _ fun ω => sa_phi_abs hl (Y i ω))
  have ham : ∀ i, Measurable (a i) := fun i => (ha i i le_rfl).mono (hG i) le_rfl
  have hprod : ∀ i, MemLp (fun ω => a i ω * (Y i ω - clip l (Y i ω))) 2 P := fun i =>
    (hφL i).of_le_mul (c := A) ((ham i).mul (hφY i)).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (haA i ω) (norm_nonneg _))
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert j s hj ih =>
    have hnot : j ∉ s := fun h => lt_irrefl _ (hj j h)
    set S : Ω → ℝ := fun ω => ∑ i ∈ s, a i ω * (Y i ω - clip l (Y i ω)) with hS
    have hSL : MemLp S 2 P := memLp_finsetSum _ fun i _ => hprod i
    have hSG : Measurable[G j] S := by
      refine Finset.measurable_sum _ fun i his => ?_
      exact (ha i j (hj i his).le).mul (hφ.comp (hY i j (hj i his)))
    have hind : ∀ {X : Ω → ℝ} {g : ℝ → ℝ}, Measurable[G j] X → Measurable g →
        ∫ ω, X ω * g (Y j ω) ∂P = (∫ ω, X ω ∂P) * ∫ z, g z ∂(gaussianReal 0 v) := by
      intro X g hX hg
      have h1 : IndepFun X (fun ω => g (Y j ω)) P := by
        have h2 : IndepFun X (Y j) P := by
          rw [IndepFun_iff_Indep]
          exact indep_of_indep_of_le_left (hi j).symm hX.comap_le
        exact h2.comp measurable_id hg
      rw [h1.integral_fun_mul_eq_mul_integral (hX.mono (hG j) le_rfl).aestronglyMeasurable
        (hg.comp (hYm j)).aestronglyMeasurable, ← hlaw j,
        integral_map (hYm j).aemeasurable hg.aestronglyMeasurable]
    have e1 : ∫ ω, (S ω * a j ω) * (Y j ω - clip l (Y j ω)) ∂P = 0 := by
      rw [hind (X := fun ω => S ω * a j ω) (g := fun z => z - clip l z)
          (hSG.mul (ha j j le_rfl)) hφ,
        sa_odd v (fun z => by rw [sa_clip_neg hl]; ring) hφ, mul_zero]
    have e2 : ∫ ω, a j ω ^ 2 * (Y j ω - clip l (Y j ω)) ^ 2 ∂P =
        (∫ ω, a j ω ^ 2 ∂P) * ∫ z, (z - clip l z) ^ 2 ∂(gaussianReal 0 v) :=
      hind (X := fun ω => a j ω ^ 2) (g := fun z => (z - clip l z) ^ 2)
        ((ha j j le_rfl).pow_const 2) (hφ.pow_const 2)
    have i1 : Integrable (fun ω => S ω ^ 2) P := hSL.integrable_sq
    have i2 : Integrable (fun ω => (S ω * a j ω) * (Y j ω - clip l (Y j ω))) P := by
      refine (hSL.integrable_mul (hprod j)).congr (ae_of_all _ fun ω => ?_)
      simp only [Pi.mul_apply]; ring
    have i3 : Integrable (fun ω => a j ω ^ 2 * (Y j ω - clip l (Y j ω)) ^ 2) P := by
      refine (hprod j).integrable_sq.congr (ae_of_all _ fun ω => ?_)
      simp only; ring
    have i4 : Integrable (fun ω => S ω ^ 2 + 2 * ((S ω * a j ω) * (Y j ω - clip l (Y j ω)))) P :=
      i1.add (i2.const_mul 2)
    calc _ = ∫ ω, (S ω ^ 2 + 2 * ((S ω * a j ω) * (Y j ω - clip l (Y j ω))) +
          a j ω ^ 2 * (Y j ω - clip l (Y j ω)) ^ 2) ∂P := by
          refine integral_congr_ae (ae_of_all _ fun ω => ?_)
          simp only [hS]
          rw [Finset.sum_insert hnot]; ring
      _ = _ := by
          rw [integral_add i4 i3, integral_add i1 (i2.const_mul 2),
            integral_const_mul, e1, e2, ih, Finset.sum_insert hnot]
          ring
end abs

/-- the σ-algebra generated by the noise inside `S` -/
@[reducible]
private def sa_G (w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ) (S : Set (ℝ × ℝ)) : MeasurableSpace (ℕ → ℝ) :=
  MeasurableSpace.comap
    (fun ω (I : { A : Set (ℝ × ℝ) // IsAdmissible A ∧ A ⊆ S }) => w I.1 ω) MeasurableSpace.pi

section noise
variable {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ}

private lemma sa_G_meas {S A : Set (ℝ × ℝ)} (hA : IsAdmissible A) (h : A ⊆ S) :
    Measurable[sa_G w S] (w A) := by
  have h1 : Measurable[sa_G w S]
      (fun ω (I : { A : Set (ℝ × ℝ) // IsAdmissible A ∧ A ⊆ S }) => w I.1 ω) :=
    comap_measurable _
  exact (measurable_pi_apply (⟨A, hA, h⟩ : { A : Set (ℝ × ℝ) // IsAdmissible A ∧ A ⊆ S })).comp h1

private lemma sa_G_le_iff {S : Set (ℝ × ℝ)} {m : MeasurableSpace (ℕ → ℝ)}
    (h : ∀ A, IsAdmissible A → A ⊆ S → Measurable[m] (w A)) : sa_G w S ≤ m :=
  Measurable.comap_le (measurable_pi_iff.2 fun I => h I.1 I.2.1 I.2.2)

private lemma sa_G_mono {S T : Set (ℝ × ℝ)} (h : S ⊆ T) : sa_G w S ≤ sa_G w T :=
  sa_G_le_iff fun _ hA hS => sa_G_meas hA (hS.trans h)

private lemma sa_indep (hw : IsWN w) {S B : Set (ℝ × ℝ)} (hB : IsAdmissible B)
    (hd : ∀ x ∈ B, x ∉ S) : Indep (MeasurableSpace.comap (w B) inferInstance) (sa_G w S) gI := by
  have : IsProbabilityMeasure gI := hw.gauss.isProbabilityMeasure
  let X : { A : Set (ℝ × ℝ) // IsAdmissible A ∧ A ⊆ S } → (ℕ → ℝ) → ℝ := fun I => w I.1
  let Z : Unit → (ℕ → ℝ) → ℝ := fun _ => w B
  let f : { A : Set (ℝ × ℝ) // IsAdmissible A ∧ A ⊆ S } ⊕ Unit → { A // IsAdmissible A } :=
    Sum.elim (fun I => ⟨I.1, I.2.1⟩) fun _ => ⟨B, hB⟩
  have hXZ : IsGaussianProcess (Sum.elim X Z) gI := by
    have h := hw.gauss.comp_right f
    convert h using 1
    funext i
    rcases i with i | i <;> rfl
  have hI := hXZ.indepFun_of_covariance_eq_zero (fun s => (hw.meas _ s.2.1).aemeasurable)
    (fun _ => (hw.meas _ hB).aemeasurable) fun s _ => by
      rw [covariance_eq_sub (hw.memLp _ s.2.1) (hw.memLp _ hB), hw.mean _ s.2.1, zero_mul, sub_zero]
      have h0 : s.1 ∩ B = ∅ := by
        ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        exact fun hx hx' => hd x hx' (s.2.2 hx)
      have := (hw.cov _ _ s.2.1 hB).2
      rw [h0] at this
      simpa using this
  have hI2 := hI.symm.comp (measurable_pi_apply ()) measurable_id
  rw [IndepFun_iff_Indep] at hI2
  exact hI2

private lemma sa_law (hw : IsWN w) {B : Set (ℝ × ℝ)} (hB : IsAdmissible B) :
    gI.map (w B) = gaussianReal 0 (volume B).toReal.toNNReal := by
  have : IsProbabilityMeasure gI := hw.gauss.isProbabilityMeasure
  have h := (hw.gauss.hasGaussianLaw_eval ⟨B, hB⟩).map_eq_gaussianReal
  have e : ∫ ω, w B ω ^ 2 ∂gI = (volume B).toReal := by
    have := (hw.cov B B hB hB).2
    simpa [pow_two] using this
  rw [variance_of_integral_eq_zero (hw.meas _ hB).aemeasurable (hw.mean _ hB), hw.mean _ hB, e] at h
  exact h

/-- the past of the cell `(k, i)` -/
private def sa_past (p : Par) (q : ℕ ×ₗ ℤ) : Set (ℝ × ℝ) :=
  {x | x.1 ≤ (ofLex q).1 * p.τ ∨ (x.1 ≤ ((ofLex q).1 + 1) * p.τ ∧ x.2 ≤ (ofLex q).2 * p.h)}

private lemma sa_tcell_vol {p : Par} {Lp : ℝ} (hp : p.Ok Lp) (k : ℕ) (i : ℤ) :
    volume (tcell p k i) = ENNReal.ofReal (p.τ * p.h) := by
  unfold tcell cell
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
    ← ENNReal.ofReal_mul (by nlinarith [hp.τ_pos])]
  congr 1; ring

private lemma sa_tcell_adm {p : Par} {Lp : ℝ} (hp : p.Ok Lp) (k : ℕ) (i : ℤ) :
    IsAdmissible (tcell p k i) :=
  ⟨measurableSet_Ioc.prod measurableSet_Ioc, by rw [sa_tcell_vol hp]; exact ENNReal.ofReal_lt_top⟩

private lemma sa_tcell_past {p : Par} {Lp : ℝ} (hp : p.Ok Lp) {q r : ℕ ×ₗ ℤ} (h : q < r) :
    tcell p (ofLex q).1 (ofLex q).2 ⊆ sa_past p r := by
  rintro ⟨t, x⟩ ⟨⟨_, ht⟩, ⟨_, hx⟩⟩
  simp only at ht hx
  rcases Prod.Lex.lt_iff.1 h with h | ⟨h, h'⟩
  · left
    have : ((ofLex q).1 : ℝ) + 1 ≤ (ofLex r).1 := by exact_mod_cast h
    exact ht.trans (mul_le_mul_of_nonneg_right this hp.τ_pos.le)
  · right
    have : ((ofLex q).2 : ℝ) + 1 ≤ (ofLex r).2 := by exact_mod_cast h'
    exact ⟨by rw [← h]; exact ht, hx.trans (mul_le_mul_of_nonneg_right this hp.h_pos.le)⟩

private lemma sa_tcell_disj {p : Par} (q : ℕ ×ₗ ℤ) :
    ∀ x ∈ tcell p (ofLex q).1 (ofLex q).2, x ∉ sa_past p q := by
  rintro ⟨t, x⟩ ⟨⟨ht, _⟩, ⟨hx, _⟩⟩ (h | ⟨_, h⟩)
  · exact absurd h (not_le.2 ht)
  · exact absurd h (not_le.2 hx)

private lemma sa_past_mono {p : Par} {Lp : ℝ} (hp : p.Ok Lp) {q r : ℕ ×ₗ ℤ} (h : q ≤ r) :
    Iic (((ofLex q).1 : ℝ) * p.τ) ×ˢ (univ : Set ℝ) ⊆ sa_past p r := by
  rintro ⟨t, x⟩ ⟨ht, _⟩
  left
  have h1 : (ofLex q).1 ≤ (ofLex r).1 := by
    rcases Prod.Lex.le_iff.1 h with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  exact le_trans ht (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hp.τ_pos.le)
end noise

private theorem exists_filtration {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ} (hw : IsWN w) :
    ∃ F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → ℝ)), IsWhiteNoise F gI w ∧
      (∀ (p : Par) (Lp : ℝ), p.Ok Lp → ∀ (K : ℕ) (a : ℕ → ℤ → (ℕ → ℝ) → ℝ),
        (∀ (k : ℕ) (i : ℤ) (t : ℝ≥0), (t : ℝ) = (k : ℝ) * p.τ → Measurable[F t] (a k i)) →
        (∃ A, ∀ k i ω, |a k i ω| ≤ A) →
        -- sub-Gaussian bound
        (∀ V : ℝ, (∀ ω, ∑ k ∈ Finset.range K, ∑ i ∈ box p, a k i ω ^ 2 * (p.τ * p.h) ≤ V) →
          Integrable (fun ω => Real.exp (∑ k ∈ Finset.range K, ∑ i ∈ box p,
            a k i ω * clip p.lev (w (tcell p k i) ω))) gI ∧
          ∫ ω, Real.exp (∑ k ∈ Finset.range K, ∑ i ∈ box p,
            a k i ω * clip p.lev (w (tcell p k i) ω))
            ∂gI ≤ Real.exp (V / 2)) ∧
        -- orthogonality for the clipping error
        ∫ ω, (∑ k ∈ Finset.range K, ∑ i ∈ box p, a k i ω *
            (w (tcell p k i) ω - clip p.lev (w (tcell p k i) ω))) ^ 2 ∂gI =
          (∑ k ∈ Finset.range K, ∑ i ∈ box p, ∫ ω, a k i ω ^ 2 ∂gI) *
            ∫ z, (z - clip p.lev z) ^ 2 ∂(gaussianReal 0 (Real.toNNReal (p.τ * p.h)))) := by
  have hP : IsProbabilityMeasure gI := hw.gauss.isProbabilityMeasure
  have hle : ∀ S, sa_G w S ≤ MeasurableSpace.pi := fun S => sa_G_le_iff fun A hA _ => hw.meas A hA
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
    { seq := fun t => sa_G w (Iic (t : ℝ) ×ˢ univ)
      mono' := fun s t hst => sa_G_mono (prod_mono (Iic_subset_Iic.2 hst) subset_rfl)
      le' := fun t => hle _ }
  refine ⟨F, ⟨hw.meas, hw.gauss, hw.memLp, hw.mean, hw.cov,
    fun t A hA h => (sa_G_meas hA h).stronglyMeasurable, fun t A hA h => ?_⟩, ?_⟩
  · refine sa_indep hw hA fun x hx hx' => ?_
    exact absurd (show x.1 ≤ (t : ℝ) from hx'.1) (not_le.2 (h hx).1)
  intro p Lp hp K a ha hA
  obtain ⟨A, hA⟩ := hA
  obtain ⟨s, hs⟩ : ∃ s : Finset (ℕ ×ₗ ℤ), ∀ f : ℕ → ℤ → ℝ,
      ∑ k ∈ Finset.range K, ∑ i ∈ box p, f k i = ∑ q ∈ s, f (ofLex q).1 (ofLex q).2 :=
    ⟨(Finset.range K ×ˢ box p).map toLex.toEmbedding, fun f => by
      rw [Finset.sum_map, Finset.sum_product]; rfl⟩
  have hτ : (0 : ℝ) ≤ p.τ * p.h := mul_nonneg hp.τ_pos.le hp.h_pos.le
  have hv : ((p.τ * p.h).toNNReal : ℝ) = p.τ * p.h := Real.coe_toNNReal _ hτ
  let G : ℕ ×ₗ ℤ → MeasurableSpace (ℕ → ℝ) := fun q => sa_G w (sa_past p q)
  have hG : ∀ q, G q ≤ MeasurableSpace.pi := fun q => hle _
  have ha' : ∀ q r : ℕ ×ₗ ℤ, q ≤ r → Measurable[G r] (a (ofLex q).1 (ofLex q).2) := fun q r h =>
    (ha (ofLex q).1 (ofLex q).2 ⟨(ofLex q).1 * p.τ, by have := hp.τ_pos; positivity⟩ rfl).mono
      (sa_G_mono (sa_past_mono hp h)) le_rfl
  have hY : ∀ q r : ℕ ×ₗ ℤ, q < r → Measurable[G r] (w (tcell p (ofLex q).1 (ofLex q).2)) :=
    fun q r h => sa_G_meas (sa_tcell_adm hp _ _) (sa_tcell_past hp h)
  have hYm : ∀ q : ℕ ×ₗ ℤ, Measurable (w (tcell p (ofLex q).1 (ofLex q).2)) :=
    fun q => hw.meas _ (sa_tcell_adm hp _ _)
  have hi : ∀ q : ℕ ×ₗ ℤ, Indep (MeasurableSpace.comap (w (tcell p (ofLex q).1 (ofLex q).2))
      inferInstance) (G q) gI := fun q => sa_indep hw (sa_tcell_adm hp _ _) (sa_tcell_disj q)
  have hlaw : ∀ q : ℕ ×ₗ ℤ, gI.map (w (tcell p (ofLex q).1 (ofLex q).2)) =
      gaussianReal 0 (p.τ * p.h).toNNReal := fun q => by
    rw [sa_law hw (sa_tcell_adm hp _ _), sa_tcell_vol hp, ENNReal.toReal_ofReal hτ]
  simp only [hs]
  refine ⟨fun V hV => ?_, ?_⟩
  · exact sa_exp' (a := fun q => a (ofLex q).1 (ofLex q).2) (G := G)
      (Y := fun q => w (tcell p (ofLex q).1 (ofLex q).2)) hp.lev_nonneg hG ha'
      (fun q => hA _ _) hY hYm hi hlaw s V (fun ω => by rw [hv]; exact hV ω)
  · exact sa_orth (a := fun q => a (ofLex q).1 (ofLex q).2) (G := G)
      (Y := fun q => w (tcell p (ofLex q).1 (ofLex q).2)) hp.lev_nonneg hG ha'
      (fun q => hA _ _) hY hYm hi hlaw s

/-! ### The explicit scheme -/

section SB
variable {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ} {p : Par} {f β : ℝ → ℝ} {Lp : ℝ}

private theorem sg_nonneg {κ z : ℝ} (hκ : 0 ≤ κ) (hz : z ∈ Icc (0 : ℝ) 1) : 0 ≤ sg κ z :=
  le_min (Real.sqrt_nonneg _)
    (le_min (mul_nonneg hκ hz.1) (mul_nonneg hκ (sub_nonneg.2 hz.2)))

private theorem sg_le {κ z : ℝ} (_hz : z ∈ Icc (0 : ℝ) 1) : sg κ z ≤ wfNoise z ∧ sg κ z ≤ 1 / 2 :=
    by
  have h : sg κ z ≤ wfNoise z := min_le_left _ _
  refine ⟨h, h.trans ?_⟩
  unfold wfNoise
  rw [Real.sqrt_le_left (by norm_num)]
  nlinarith [sq_nonneg (z - 1 / 2)]

private lemma sb_wf_le {κ a b : ℝ} (hκ : 0 < κ) (ha : 0 ≤ a) (hb1 : b ≤ 1)
    (h : κ * a < Real.sqrt (a * b)) : Real.sqrt (a * b) ≤ 1 / κ := by
  have h2 : (κ * a) ^ 2 < a * b := (Real.lt_sqrt (by positivity)).1 h
  have ha' : 0 < a := by
    rcases ha.eq_or_lt with h0 | h0
    · rw [← h0] at h2
      simp at h2
    · exact h0
  have h3 : κ ^ 2 * a < b := by
    have : a * (κ ^ 2 * a) < a * b := by nlinarith
    exact lt_of_mul_lt_mul_left this ha
  rw [Real.sqrt_le_left (by positivity), div_pow, one_pow, le_div_iff₀ (by positivity)]
  nlinarith

private theorem sg_close {κ z : ℝ} (hκ : 0 < κ) (hz : z ∈ Icc (0 : ℝ) 1) :
    |wfNoise z - sg κ z| ≤ 1 / κ := by
  have h0 := sg_nonneg hκ.le hz
  have h1 := (sg_le (κ := κ) hz).1
  rw [abs_of_nonneg (sub_nonneg.2 h1)]
  by_cases ha : κ * z < wfNoise z
  · have := sb_wf_le hκ hz.1 (by linarith [hz.1]) ha
    unfold wfNoise at *
    linarith
  by_cases hb : κ * (1 - z) < wfNoise z
  · have := sb_wf_le (b := z) hκ (sub_nonneg.2 hz.2) hz.2 (by rwa [mul_comm (1 - z)])
    rw [mul_comm (1 - z)] at this
    unfold wfNoise at *
    linarith
  · have : sg κ z = wfNoise z := min_eq_left (le_min (not_lt.1 ha) (not_lt.1 hb))
    rw [this, sub_self]
    positivity

private lemma sb_clip {a : ℝ} (ha : 0 ≤ a) (z : ℝ) : |clip a z| ≤ a :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma sb_cell (hh : 0 < p.h) {i j : ℤ} {y : ℝ} (hi : y ∈ cell p i) (hj : y ∈ cell p j) :
    ¬ i < j := by
  intro h
  have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  have h2 := mul_le_mul_of_nonneg_right h1 hh.le
  linarith [hi.2, hj.1]

private theorem Tn_bound (hp : p.Ok Lp) (k : ℕ) (y : ℝ) (ω : ℕ → ℝ) :
    |Tn w p k y ω| ≤ p.lev / p.h := by
  have hh := hp.h_pos
  have hl := hp.lev_nonneg
  unfold Tn
  by_cases h : ∃ i ∈ box p, y ∈ cell p i
  · obtain ⟨i, hi, hy⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi, indicator_of_mem hy, abs_div, abs_of_pos hh]
    · exact div_le_div_of_nonneg_right (sb_clip hl _) hh.le
    · intro j _ hj
      refine indicator_of_notMem (fun hyj => ?_) _
      rcases lt_or_gt_of_ne hj with h | h
      · exact sb_cell hh hyj hy h
      · exact sb_cell hh hy hyj h
  · push Not at h
    rw [Finset.sum_eq_zero fun i hi => indicator_of_notMem (h i hi) _, abs_zero]
    positivity

/-- measurability of the heat average in all variables -/
private lemma sb_ha_meas {Ω : Type*} [MeasurableSpace Ω] {g : ℝ → Ω → ℝ}
    (hg : Measurable fun q : ℝ × Ω => g q.1 q.2) :
    Measurable fun q : (ℝ × ℝ) × Ω => ha q.1.1 (fun y => g y q.2) q.1.2 := by
  unfold ha
  refine Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
    (hg.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Ω => (q.1.2, q.2))) ?_
  have h1 : Measurable fun q : ((ℝ × ℝ) × Ω) × ℝ =>
      heatKernel q.1.1.1 (q.1.1.2 - q.2) * g q.2 q.1.2 :=
    (hk_meas.comp (by fun_prop : Measurable fun q : ((ℝ × ℝ) × Ω) × ℝ =>
      (q.1.1.1, q.1.1.2 - q.2))).mul
      (hg.comp (by fun_prop : Measurable fun q : ((ℝ × ℝ) × Ω) × ℝ => (q.2, q.1.2)))
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

private lemma sb_ha_meas1 {Ω : Type*} [MeasurableSpace Ω] {g : ℝ → Ω → ℝ}
    (hg : Measurable fun q : ℝ × Ω => g q.1 q.2) (r x : ℝ) :
    Measurable fun ω => ha r (fun y => g y ω) x :=
  (sb_ha_meas hg).comp (by fun_prop : Measurable fun ω : Ω => ((r, x), ω))

private lemma sb_sg_meas (κ : ℝ) : Measurable (sg κ) := by
  unfold sg wfNoise
  fun_prop

private lemma sb_cell_meas (i : ℤ) : MeasurableSet (cell p i) := measurableSet_Ioc

private lemma sb_clip_meas (a : ℝ) : Measurable (clip a) := by
  unfold clip
  fun_prop

private lemma sb_Tn_meas {Ω : Type*} [MeasurableSpace Ω] (ι : Ω → ℕ → ℝ) (k : ℕ)
    (hm : ∀ i, Measurable fun ω => w (tcell p k i) (ι ω)) :
    Measurable fun q : ℝ × Ω => Tn w p k q.1 (ι q.2) := by
  unfold Tn
  refine Finset.measurable_sum _ fun i _ => ?_
  have h1 : Measurable fun q : ℝ × Ω => clip p.lev (w (tcell p k i) (ι q.2)) / p.h :=
    ((sb_clip_meas _).comp ((hm i).comp measurable_snd)).div_const _
  exact h1.indicator (measurable_fst (sb_cell_meas (p := p) i))

private lemma sb_st_meas {Ω : Type*} [MeasurableSpace Ω] (ι : Ω → ℕ → ℝ) (hf : Continuous f)
    (hβ : Continuous β) (k : ℕ) (hm : ∀ j < k, ∀ i, Measurable fun ω => w (tcell p j i) (ι ω)) :
    Measurable fun q : ℝ × Ω => st w p f β k q.1 (ι q.2) := by
  induction k with
  | zero => exact hf.measurable.comp measurable_fst
  | succ k ih =>
    have ih := ih fun j hj => hm j (hj.trans k.lt_succ_self)
    have h1 := (ih.add ((hβ.measurable.comp ih).const_mul p.τ)).add
      (((sb_sg_meas p.κ).comp ih).mul (sb_Tn_meas ι k (hm k k.lt_succ_self)))
    exact (sb_ha_meas (g := fun y ω => st w p f β k y (ι ω) + p.τ * β (st w p f β k y (ι ω))
      + sg p.κ (st w p f β k y (ι ω)) * Tn w p k y (ι ω)) h1).comp
      (by fun_prop : Measurable fun q : ℝ × Ω => ((p.τ, q.1), q.2))

private lemma sb_st_meas1 (hf : Continuous f) (hβ : Continuous β) (k : ℕ) (ω : ℕ → ℝ) :
    Measurable fun y => st w p f β k y ω :=
  (sb_st_meas (w := w) (p := p) (Ω := Unit) (fun _ => ω) hf hβ k
    fun _ _ _ => measurable_const).comp (by fun_prop : Measurable fun y : ℝ => (y, ()))

private lemma sb_Tn_meas1 (k : ℕ) (ω : ℕ → ℝ) : Measurable fun y => Tn w p k y ω :=
  (sb_Tn_meas (w := w) (p := p) (Ω := Unit) (fun _ => ω) k fun _ => measurable_const).comp
    (by fun_prop : Measurable fun y : ℝ => (y, ()))

private lemma sb_step (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|)
    (h0 : 0 ≤ β 0) (h1 : β 1 ≤ 0) (hp : p.Ok Lp) {z T : ℝ} (hz : z ∈ Icc (0 : ℝ) 1)
    (hT : |T| ≤ p.lev / p.h) : z + p.τ * β z + sg p.κ z * T ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hz0, hz1⟩ := hz
  have hz' : 0 ≤ 1 - z := sub_nonneg.2 hz1
  have a0 := hL z ⟨hz0, hz1⟩ 0 ⟨le_rfl, zero_le_one⟩
  have a1 := hL z ⟨hz0, hz1⟩ 1 ⟨zero_le_one, le_rfl⟩
  rw [sub_zero, abs_of_nonneg hz0] at a0
  rw [abs_sub_comm z 1, abs_of_nonneg hz'] at a1
  have b0 := mul_le_mul_of_nonneg_left (show -(Lp * z) ≤ β z by linarith [(abs_le.1 a0).1])
    hp.τ_pos.le
  have b1 := mul_le_mul_of_nonneg_left (show β z ≤ Lp * (1 - z) by linarith [(abs_le.1 a1).2])
    hp.τ_pos.le
  have c0 := mul_le_mul_of_nonneg_right hp.drift hz0
  have c1 := mul_le_mul_of_nonneg_right hp.drift hz'
  have hs := sg_nonneg hp.κ_nonneg ⟨hz0, hz1⟩
  have s0 : sg p.κ z ≤ p.κ * z := (min_le_right _ _).trans (min_le_left _ _)
  have s1 : sg p.κ z ≤ p.κ * (1 - z) := (min_le_right _ _).trans (min_le_right _ _)
  have hl : 0 ≤ p.lev / p.h := div_nonneg hp.lev_nonneg hp.h_pos.le
  have hT' : |sg p.κ z * T| ≤ sg p.κ z * (p.lev / p.h) := by
    rw [abs_mul, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left hT hs
  have hn : p.κ * (p.lev / p.h) ≤ 1 / 2 := by
    rw [← mul_div_assoc]
    exact hp.noise
  have d0 := mul_le_mul_of_nonneg_right s0 hl
  have d1 := mul_le_mul_of_nonneg_right s1 hl
  have e0 := mul_le_mul_of_nonneg_right hn hz0
  have e1 := mul_le_mul_of_nonneg_right hn hz'
  have hT1 := (abs_le.1 hT').1
  have hT2 := (abs_le.1 hT').2
  constructor
  · nlinarith
  · nlinarith

private lemma sb_G_meas (hf : Continuous f) (hβ : Continuous β) (k : ℕ) (ω : ℕ → ℝ) :
    Measurable fun y => st w p f β k y ω + p.τ * β (st w p f β k y ω)
      + sg p.κ (st w p f β k y ω) * Tn w p k y ω :=
  have h := sb_st_meas1 (w := w) (p := p) hf hβ k ω
  (h.add ((hβ.measurable.comp h).const_mul p.τ)).add
    (((sb_sg_meas p.κ).comp h).mul (sb_Tn_meas1 k ω))

private theorem st_mem (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hβ : Continuous β)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) (h0 : 0 ≤ β 0)
    (h1 : β 1 ≤ 0) (hp : p.Ok Lp) (k : ℕ) (x : ℝ) (ω : ℕ → ℝ) :
    st w p f β k x ω ∈ Icc (0 : ℝ) 1 := by
  induction k generalizing x with
  | zero => exact hfm x
  | succ k ih =>
    exact ha_mem hp.τ_pos.le (sb_G_meas hf hβ k ω)
      (fun y => sb_step hL h0 h1 hp (ih y) (Tn_bound hp k y ω)) x

private lemma sb_adm (_hp : p.Ok Lp) (k : ℕ) (i : ℤ) : IsAdmissible (tcell p k i) := by
  refine ⟨measurableSet_Ioc.prod measurableSet_Ioc, ?_⟩
  unfold tcell cell
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private theorem st_meas (hw : IsWN w) (hf : Continuous f) (hβ : Continuous β) (hp : p.Ok Lp)
    (k : ℕ) : Measurable (fun q : ℝ × (ℕ → ℝ) => st w p f β k q.1 q.2) :=
  sb_st_meas (fun ω => ω) hf hβ k fun j _ i => hw.meas _ (sb_adm hp j i)

private lemma sb_floor (hp : p.Ok Lp) (t : ℝ≥0) :
    (⌊(t : ℝ) / p.τ⌋₊ : ℝ) * p.τ ≤ t :=
  (le_div_iff₀ hp.τ_pos).1 (Nat.floor_le (div_nonneg t.2 hp.τ_pos.le))

private theorem uu_mem (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hβ : Continuous β)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) (h0 : 0 ≤ β 0)
    (h1 : β 1 ≤ 0) (hp : p.Ok Lp) (t : ℝ≥0) (x : ℝ) (ω : ℕ → ℝ) :
    uu w p f β t x ω ∈ Icc (0 : ℝ) 1 :=
  ha_mem (sub_nonneg.2 (sb_floor hp t)) (sb_st_meas1 hf hβ _ ω)
    (fun y => st_mem hf hfm hβ hL h0 h1 hp _ y ω) x

private theorem uu_zero (_hp : p.Ok Lp) (x : ℝ) (ω : ℕ → ℝ) : uu w p f β 0 x ω = f x := by
  simp [uu, ha, st]

private theorem uu_meas (hw : IsWN w) (hf : Continuous f) (hβ : Continuous β) (hp : p.Ok Lp) :
    Measurable (fun q : (ℝ≥0 × ℝ) × (ℕ → ℝ) => uu w p f β q.1.1 q.1.2 q.2) := by
  have h1 : Measurable fun q : ℕ × ((ℝ × ℝ) × (ℕ → ℝ)) =>
      ha q.2.1.1 (fun y => st w p f β q.1 y q.2.2) q.2.1.2 :=
    measurable_from_prod_countable_right fun n =>
      sb_ha_meas (g := st w p f β n) (st_meas hw hf hβ hp n)
  have h2 : Measurable fun q : (ℝ≥0 × ℝ) × (ℕ → ℝ) => ⌊(q.1.1 : ℝ) / p.τ⌋₊ :=
    Nat.measurable_floor.comp (by fun_prop)
  have h3 : Measurable fun q : (ℝ≥0 × ℝ) × (ℕ → ℝ) => (⌊(q.1.1 : ℝ) / p.τ⌋₊ : ℝ) :=
    measurable_from_nat.comp h2
  exact h1.comp (h2.prodMk ((((by fun_prop : Measurable fun q : (ℝ≥0 × ℝ) × (ℕ → ℝ) =>
    (q.1.1 : ℝ)).sub (h3.mul_const p.τ)).prodMk (by fun_prop)).prodMk measurable_snd))

private theorem st_adapted {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → ℝ))}
    (_hw : IsWN w) (hF : IsWhiteNoise F gI w) (hf : Continuous f) (hβ : Continuous β)
    (hp : p.Ok Lp) (k : ℕ) (t : ℝ≥0) (ht : k * p.τ ≤ (t : ℝ)) :
    Measurable[MeasurableSpace.prod inferInstance (F t)]
      (fun q : ℝ × (ℕ → ℝ) => st w p f β k q.1 q.2) := by
  refine @sb_st_meas w p f β (ℕ → ℝ) (F t) (fun ω => ω) hf hβ k fun j hj i => ?_
  refine (hF.2.2.2.2.2.1 t _ (sb_adm hp j i) fun q hq => ⟨?_, trivial⟩).measurable
  have h1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
  exact hq.1.2.trans ((mul_le_mul_of_nonneg_right h1 hp.τ_pos.le).trans ht)

private theorem uu_adapted {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → ℝ))}
    (hw : IsWN w) (hF : IsWhiteNoise F gI w) (hf : Continuous f) (hβ : Continuous β)
    (hp : p.Ok Lp) (t : ℝ≥0) (x : ℝ) : Measurable[F t] (uu w p f β t x) :=
  @sb_ha_meas1 (ℕ → ℝ) (F t) (st w p f β ⌊(t : ℝ) / p.τ⌋₊)
    (st_adapted hw hF hf hβ hp _ t (sb_floor hp t)) _ x

private lemma sb_int (r x : ℝ) {g : ℝ → ℝ} {C : ℝ} (hg : Measurable g) (hC : ∀ y, |g y| ≤ C) :
    Integrable fun y => heatKernel r (x - y) * g y := by
  refine ((hk_integrable r x).mul_const C).mono'
    ((hk_integrable r x).aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (hC y) (hk_nonneg _ _)

private lemma sb_ha_add {r : ℝ} (hr : 0 < r) (x : ℝ) {g g' : ℝ → ℝ} {C C' : ℝ} (hg : Measurable g)
    (hC : ∀ y, |g y| ≤ C) (hg' : Measurable g') (hC' : ∀ y, |g' y| ≤ C') :
    ha r (fun y => g y + g' y) x = ha r g x + ha r g' x := by
  simp only [ha, ite_eq_right hr.ne', mul_add]
  exact integral_add (sb_int r x hg hC) (sb_int r x hg' hC')

private lemma sb_sum (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hβ : Continuous β)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) (h0 : 0 ≤ β 0)
    (h1 : β 1 ≤ 0) (hp : p.Ok Lp) (x : ℝ) (ω : ℕ → ℝ) (K : ℕ) : ∀ s : ℝ, 0 ≤ s →
    ha s (fun y => st w p f β K y ω) x = ha (s + K * p.τ) f x +
      ∑ k ∈ Finset.range K, ha (s + (K - k) * p.τ) (fun y => p.τ * β (st w p f β k y ω)
        + sg p.κ (st w p f β k y ω) * Tn w p k y ω) x := by
  induction K with
  | zero =>
    intro s _
    simp [st]
  | succ K ih =>
    intro s hs
    have hm := sb_G_meas (w := w) (p := p) hf hβ K ω
    have hS := sb_st_meas1 (w := w) (p := p) hf hβ K ω
    have hSm := fun y => st_mem (w := w) hf hfm hβ hL h0 h1 hp K y ω
    have hGm := fun y => sb_step hL h0 h1 hp (hSm y) (Tn_bound (w := w) hp K y ω)
    have hD : Measurable fun y => p.τ * β (st w p f β K y ω)
        + sg p.κ (st w p f β K y ω) * Tn w p K y ω :=
      ((hβ.measurable.comp hS).const_mul p.τ).add
        (((sb_sg_meas p.κ).comp hS).mul (sb_Tn_meas1 K ω))
    have e1 : ha s (fun y => st w p f β (K + 1) y ω) x =
        ha (s + p.τ) (fun y => st w p f β K y ω + p.τ * β (st w p f β K y ω)
          + sg p.κ (st w p f β K y ω) * Tn w p K y ω) x :=
      ha_comp hs hp.τ_pos.le hm (fun y => abs_le.2 ⟨by linarith [(hGm y).1], (hGm y).2⟩) x
    have hsτ : 0 < s + p.τ := add_pos_of_nonneg_of_pos hs hp.τ_pos
    have e2 := sb_ha_add hsτ x hS
      (fun y => abs_le.2 ⟨by linarith [(hSm y).1], (hSm y).2⟩) hD (C' := 1) (fun y => abs_le.2
        ⟨by linarith [(hGm y).1, (hSm y).2], by linarith [(hGm y).2, (hSm y).1]⟩)
    simp only [← add_assoc] at e2
    rw [e1, e2, ih (s + p.τ) hsτ.le, Finset.sum_range_succ, ← add_assoc]
    push_cast
    congr 1
    · congr 1
      · congr 1
        ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        ring
    · congr 1
      ring

private lemma sb_expand (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hβ : Continuous β)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) (h0 : 0 ≤ β 0)
    (h1 : β 1 ≤ 0) (hp : p.Ok Lp) (x : ℝ) (ω : ℕ → ℝ) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ha r (fun y => p.τ * β (st w p f β k y ω)
        + sg p.κ (st w p f β k y ω) * Tn w p k y ω) x =
      p.τ * (∫ y, heatKernel r (x - y) * β (st w p f β k y ω)) +
      ∑ i ∈ box p, ((1 / p.h) * ∫ y in cell p i, heatKernel r (x - y) *
        sg p.κ (st w p f β k y ω)) * clip p.lev (w (tcell p k i) ω) := by
  have hS := sb_st_meas1 (w := w) (p := p) hf hβ k ω
  have hSm := fun y => st_mem (w := w) hf hfm hβ hL h0 h1 hp k y ω
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hβ.continuousOn (s := Icc 0 1))
  have i1 : Integrable fun y => heatKernel r (x - y) * β (st w p f β k y ω) :=
    sb_int r x (hβ.measurable.comp hS) fun y => hC _ (hSm y)
  have i2 : Integrable fun y => heatKernel r (x - y) * sg p.κ (st w p f β k y ω) :=
    sb_int (C := 1 / 2) r x ((sb_sg_meas p.κ).comp hS) fun y => by
      rw [abs_of_nonneg (sg_nonneg hp.κ_nonneg (hSm y))]
      exact (sg_le (hSm y)).2
  have i3 : ∀ i ∈ box p, Integrable ((cell p i).indicator fun y =>
      heatKernel r (x - y) * sg p.κ (st w p f β k y ω) *
        (clip p.lev (w (tcell p k i) ω) / p.h)) := fun i _ =>
    (i2.mul_const _).indicator (sb_cell_meas i)
  have e : ∀ y, heatKernel r (x - y) * (p.τ * β (st w p f β k y ω)
        + sg p.κ (st w p f β k y ω) * Tn w p k y ω) =
      p.τ * (heatKernel r (x - y) * β (st w p f β k y ω)) +
      ∑ i ∈ box p, (cell p i).indicator (fun y => heatKernel r (x - y) *
        sg p.κ (st w p f β k y ω) * (clip p.lev (w (tcell p k i) ω) / p.h)) y := by
    intro y
    rw [Tn, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hy : y ∈ cell p i
      · simp only [indicator_of_mem hy]
        ring
      · simp only [indicator_of_notMem hy, mul_zero]
  simp only [ha, ite_eq_right hr.ne', e]
  rw [integral_add (i1.const_mul _) (integrable_finsetSum _ i3), integral_const_mul,
    integral_finsetSum _ i3]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator (sb_cell_meas i), integral_mul_const]
  ring

private theorem uu_sum (_hw : IsWN w) (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hβ : Continuous β)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) (h0 : 0 ≤ β 0)
    (h1 : β 1 ≤ 0) (hp : p.Ok Lp) (t : ℝ≥0) (x : ℝ) (ω : ℕ → ℝ) :
    uu w p f β t x ω = ha t f x +
      (∑ k ∈ Finset.range ⌊(t : ℝ) / p.τ⌋₊, p.τ * ∫ y, heatKernel (t - k * p.τ) (x - y) *
        β (st w p f β k y ω)) +
      ∑ k ∈ Finset.range ⌊(t : ℝ) / p.τ⌋₊, ∑ i ∈ box p,
        ((1 / p.h) * ∫ y in cell p i, heatKernel (t - k * p.τ) (x - y) *
          sg p.κ (st w p f β k y ω)) * clip p.lev (w (tcell p k i) ω) := by
  have hfl := sb_floor hp t
  rw [uu, sb_sum hf hfm hβ hL h0 h1 hp x ω _ _ (sub_nonneg.2 hfl), sub_add_cancel, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have h2 : (k : ℝ) < ⌊(t : ℝ) / p.τ⌋₊ := by exact_mod_cast Finset.mem_range.1 hk
  have h3 := mul_lt_mul_of_pos_right h2 hp.τ_pos
  rw [show (t : ℝ) - ⌊(t : ℝ) / p.τ⌋₊ * p.τ + (⌊(t : ℝ) / p.τ⌋₊ - k) * p.τ = t - k * p.τ by ring]
  exact sb_expand hf hfm hβ hL h0 h1 hp x ω k (by linarith)
end SB

/-! ### Moment bounds of the scheme -/

private lemma sc_tel (φ G : ℕ → ℝ) (h : ∀ j, φ (j + 1) ≤ G (j + 1) - G j) (K : ℕ) :
    ∑ k ∈ Finset.range K, φ (K - k) ≤ G K - G 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ']
    have e : ∀ k, K + 1 - (k + 1) = K - k := fun k => by omega
    simp only [e, Nat.sub_zero]
    linarith [h K]

private lemma sc_sqrt_step {τ : ℝ} (hτ : 0 < τ) (j : ℕ) :
    τ / (2 * √(((j + 1 : ℕ) : ℝ) * τ)) ≤ √(((j + 1 : ℕ) : ℝ) * τ) - √((j : ℝ) * τ) := by
  have hu : 0 < √(((j + 1 : ℕ) : ℝ) * τ) := Real.sqrt_pos.2 (by positivity)
  have hv : 0 ≤ √((j : ℝ) * τ) := Real.sqrt_nonneg _
  have h1 := Real.sq_sqrt (show 0 ≤ ((j + 1 : ℕ) : ℝ) * τ by positivity)
  have h2 := Real.sq_sqrt (show 0 ≤ (j : ℝ) * τ by positivity)
  have hvu : √((j : ℝ) * τ) ≤ √(((j + 1 : ℕ) : ℝ) * τ) :=
    Real.sqrt_le_sqrt (by push_cast; nlinarith)
  push_cast at *
  set u := √(((j : ℝ) + 1) * τ)
  set v := √((j : ℝ) * τ)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma sc_sum1 {τ : ℝ} (hτ : 0 < τ) (K : ℕ) :
    ∑ k ∈ Finset.range K, τ * (1 / √(((K - k : ℕ) : ℝ) * τ)) ≤ 2 * √((K : ℝ) * τ) := by
  refine (sc_tel (fun j => τ * (1 / √((j : ℝ) * τ))) (fun j => 2 * √((j : ℝ) * τ))
    (fun j => ?_) K).trans (by simp)
  have := sc_sqrt_step hτ j
  have e : τ * (1 / √(((j + 1 : ℕ) : ℝ) * τ)) = 2 * (τ / (2 * √(((j + 1 : ℕ) : ℝ) * τ))) := by
    field_simp
  simp only [e]
  linarith

private lemma sc_sum2 {τ : ℝ} (hτ : 0 < τ) {b : ℝ} (hb : 0 ≤ b) (K : ℕ) :
    ∑ k ∈ Finset.range K, τ * (1 / √(((K - k : ℕ) : ℝ) * τ) *
      min 2 (b ^ 2 / (((K - k : ℕ) : ℝ) * τ))) ≤ 16 * b := by
  refine (sc_tel (fun j => τ * (1 / √((j : ℝ) * τ) * min 2 (b ^ 2 / ((j : ℝ) * τ))))
    (fun j => 16 * b * (√((j : ℝ) * τ) / (√((j : ℝ) * τ) + b))) (fun j => ?_) K).trans ?_
  · have h0 := sc_sqrt_step hτ j
    have hu : 0 < √(((j + 1 : ℕ) : ℝ) * τ) := Real.sqrt_pos.2 (by positivity)
    have hv : 0 ≤ √((j : ℝ) * τ) := Real.sqrt_nonneg _
    have h1 := Real.sq_sqrt (show 0 ≤ ((j + 1 : ℕ) : ℝ) * τ by positivity)
    have hvu : √((j : ℝ) * τ) ≤ √(((j + 1 : ℕ) : ℝ) * τ) :=
      Real.sqrt_le_sqrt (by push_cast; nlinarith)
    rw [← h1]
    set u := √(((j + 1 : ℕ) : ℝ) * τ)
    set v := √((j : ℝ) * τ)
    rw [Real.sqrt_sq hu.le]
    rcases hb.eq_or_lt with rfl | hb
    · simp
    have e : 16 * b * (u / (u + b)) - 16 * b * (v / (v + b)) =
        16 * b ^ 2 * (u - v) / ((u + b) * (v + b)) := by
      field_simp; ring
    rw [e]
    have hm : min 2 (b ^ 2 / u ^ 2) * (u + b) ^ 2 ≤ 8 * b ^ 2 := by
      rcases le_total u b with h | h
      · calc _ ≤ 2 * (u + b) ^ 2 := by gcongr; exact min_le_left _ _
          _ ≤ _ := by nlinarith
      · calc _ ≤ b ^ 2 / u ^ 2 * (u + b) ^ 2 := by gcongr; exact min_le_right _ _
          _ ≤ b ^ 2 / u ^ 2 * (8 * u ^ 2) := by gcongr; nlinarith
          _ = _ := by field_simp
    have hm0 : 0 ≤ min 2 (b ^ 2 / u ^ 2) := le_min (by norm_num) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    calc τ * (1 / u * min 2 (b ^ 2 / u ^ 2)) * ((u + b) * (v + b))
        ≤ τ * (1 / u * min 2 (b ^ 2 / u ^ 2)) * ((u + b) * (u + b)) := by gcongr
      _ = τ / u * (min 2 (b ^ 2 / u ^ 2) * (u + b) ^ 2) := by ring
      _ ≤ τ / u * (8 * b ^ 2) := by gcongr
      _ = 16 * b ^ 2 * (τ / (2 * u)) := by field_simp; ring
      _ ≤ _ := by gcongr
  · have hu : 0 ≤ √((K : ℝ) * τ) := Real.sqrt_nonneg _
    have h0 : √(((0 : ℕ) : ℝ) * τ) = 0 := by simp
    have : √((K : ℝ) * τ) / (√((K : ℝ) * τ) + b) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by linarith)
    rw [h0, zero_div, mul_zero, sub_zero]
    nlinarith

private lemma sc_hk_nonpos {t : ℝ} (ht : t ≤ 0) (x : ℝ) : heatKernel t x = 0 := by
  unfold heatKernel
  split_ifs with h
  · rfl
  · rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith [Real.pi_pos]), div_zero]

private lemma sc_hk_bdd (t : ℝ) : ∃ B, 0 ≤ B ∧ ∀ x, |heatKernel t x| ≤ B := by
  rcases le_or_gt t 0 with h | h
  · exact ⟨0, le_rfl, fun x => by simp [sc_hk_nonpos h]⟩
  · exact ⟨1 / √t, by positivity, fun x => by
      rw [abs_of_nonneg (hk_nonneg _ _)]; exact hk_le_one_div_sqrt h x⟩

private lemma sc_hk_int_le (t x : ℝ) : ∫ y, heatKernel t (x - y) ≤ 1 := by
  rcases le_or_gt t 0 with h | h
  · simp [sc_hk_nonpos h]
  · exact (hk_integral h x).le

private lemma sc_mul_int {g f : ℝ → ℝ} (hg : Integrable g) (hf : Measurable f) {B : ℝ}
    (hB : ∀ y, |f y| ≤ B) : Integrable (fun y => g y * f y) :=
  Integrable.mul_bdd (c := B) hg hf.aestronglyMeasurable (ae_of_all _ fun y => by simpa using hB y)

private lemma sc_hk_meas (t x : ℝ) : Measurable (fun y => heatKernel t (x - y)) :=
  (hk_cont t).measurable.comp (measurable_const.sub measurable_id)

private lemma sc_hk_mul (t s x x' : ℝ) :
    Integrable (fun y => heatKernel t (x - y) * heatKernel s (x' - y)) := by
  obtain ⟨B, -, hB⟩ := sc_hk_bdd s
  exact sc_mul_int (hk_integrable t x) (sc_hk_meas s x') (fun y => hB _)

private lemma sc_E_space {r : ℝ} (hr : 0 < r) (x x' : ℝ) :
    ∫ y, (heatKernel r (x - y) - heatKernel r (x' - y)) ^ 2 ≤
      1 / √r * min 2 (|x - x'| ^ 2 / r) := by
  have e : (fun y => (heatKernel r (x - y) - heatKernel r (x' - y)) ^ 2) = fun y =>
      (heatKernel r (x - y) * heatKernel r (x - y) + heatKernel r (x' - y) * heatKernel r (x' - y))
      - 2 * (heatKernel r (x - y) * heatKernel r (x' - y)) := by
    ext y; ring
  have i1 : Integrable fun y => heatKernel r (x - y) * heatKernel r (x - y) +
      heatKernel r (x' - y) * heatKernel r (x' - y) := (sc_hk_mul _ _ _ _).add (sc_hk_mul _ _ _ _)
  rw [e, integral_sub i1 ((sc_hk_mul _ _ _ _).const_mul 2),
    integral_add (sc_hk_mul _ _ _ _) (sc_hk_mul _ _ _ _), integral_const_mul,
    hk_sq hr, hk_sq hr, hk_sq hr]
  have h2 : (2 * r) ≠ 0 := by positivity
  simp only [heatKernel, ite_eq_right h2, sub_self]
  have hs : 0 < √r := Real.sqrt_pos.2 hr
  have hs' : √r ≤ √(2 * Real.pi * (2 * r)) := Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  have hE : 1 - Real.exp (-(x - x') ^ 2 / (2 * (2 * r))) ≤ min 1 (|x - x'| ^ 2 / (4 * r)) := by
    refine le_min (by linarith [Real.exp_pos (-(x - x') ^ 2 / (2 * (2 * r)))]) ?_
    have := Real.add_one_le_exp (-(x - x') ^ 2 / (2 * (2 * r)))
    rw [sq_abs]
    have e : -(x - x') ^ 2 / (2 * (2 * r)) = - ((x - x') ^ 2 / (4 * r)) := by ring
    linarith
  have hE0 : 0 ≤ min 1 (|x - x'| ^ 2 / (4 * r)) := by positivity
  have h3 : 2 * min 1 (|x - x'| ^ 2 / (4 * r)) ≤ min 2 (|x - x'| ^ 2 / r) := by
    refine le_min (by linarith [min_le_left 1 (|x - x'| ^ 2 / (4 * r))]) ?_
    have h4 := min_le_right 1 (|x - x'| ^ 2 / (4 * r))
    have h5 : |x - x'| ^ 2 / (4 * r) = |x - x'| ^ 2 / r / 4 := by field_simp
    have h6 : 0 ≤ |x - x'| ^ 2 / r := by positivity
    linarith
  calc _ = 1 / √(2 * Real.pi * (2 * r)) *
        (2 * (1 - Real.exp (-(x - x') ^ 2 / (2 * (2 * r))))) := by simp; ring
    _ ≤ 1 / √(2 * Real.pi * (2 * r)) * (2 * min 1 (|x - x'| ^ 2 / (4 * r))) := by gcongr
    _ ≤ 1 / √r * (2 * min 1 (|x - x'| ^ 2 / (4 * r))) := by gcongr
    _ ≤ _ := by gcongr

private lemma sc_E_time {r r' : ℝ} (hr : 0 < r) (h : r ≤ r') (x : ℝ) :
    ∫ y, (heatKernel r (x - y) - heatKernel r' (x - y)) ^ 2 ≤ 1 / √r * min 2 ((r' - r) / r) := by
  have hi := (hk_integrable r x).sub (hk_integrable r' x)
  calc _ ≤ ∫ y, 1 / √r * |heatKernel r (x - y) - heatKernel r' (x - y)| := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) (hi.abs.const_mul _)
          (ae_of_all _ fun y => ?_)
        have h1 := hk_le_one_div_sqrt hr (x - y)
        have h2 := hk_le_one_div_sqrt (hr.trans_le h) (x - y)
        have h3 : 1 / √r' ≤ 1 / √r := by gcongr
        have h4 : |heatKernel r (x - y) - heatKernel r' (x - y)| ≤ 1 / √r :=
          abs_sub_le_iff.2 ⟨by linarith [hk_nonneg r' (x - y)], by linarith [hk_nonneg r (x - y)]⟩
        simp only
        rw [← sq_abs, sq]
        gcongr
    _ ≤ _ := by
        rw [integral_const_mul]
        gcongr
        exact hk_L1_time hr h x

private lemma sc_E_one {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ∫ y, heatKernel r (x - y) ^ 2 ≤ 1 / √r := by
  calc _ ≤ ∫ y, 1 / √r * heatKernel r (x - y) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _)
          ((hk_integrable r x).const_mul _) (ae_of_all _ fun y => ?_)
        simp only
        rw [sq]
        gcongr
        · exact hk_nonneg _ _
        · exact hk_le_one_div_sqrt hr _
    _ = _ := by rw [integral_const_mul, hk_integral hr, mul_one]

/-- difference of the kernels of the two points on the `k`-th step -/
private noncomputable def sc_g (τ t t' x x' : ℝ) (K k : ℕ) (y : ℝ) : ℝ :=
  heatKernel (t' - k * τ) (x' - y) - if k < K then heatKernel (t - k * τ) (x - y) else 0

private lemma sc_g_meas (τ t t' x x' : ℝ) (K k : ℕ) : Measurable (sc_g τ t t' x x' K k) := by
  unfold sc_g
  split_ifs
  · exact (sc_hk_meas _ _).sub (sc_hk_meas _ _)
  · exact (sc_hk_meas _ _).sub measurable_const

private lemma sc_g_int (τ t t' x x' : ℝ) (K k : ℕ) : Integrable (sc_g τ t t' x x' K k) := by
  unfold sc_g
  split_ifs
  · exact (hk_integrable _ _).sub (hk_integrable _ _)
  · simpa using hk_integrable _ _

private lemma sc_g_bdd (τ t t' x x' : ℝ) (K k : ℕ) : ∃ B, ∀ y, |sc_g τ t t' x x' K k y| ≤ B := by
  obtain ⟨B, h0, hB⟩ := sc_hk_bdd (t' - k * τ)
  obtain ⟨B', h0', hB'⟩ := sc_hk_bdd (t - k * τ)
  refine ⟨B + B', fun y => ?_⟩
  unfold sc_g
  refine (abs_sub _ _).trans (add_le_add (hB _) ?_)
  split_ifs
  · exact hB' _
  · simpa using h0'

private lemma sc_g_sq_int (τ t t' x x' : ℝ) (K k : ℕ) :
    Integrable (fun y => sc_g τ t t' x x' K k y ^ 2) := by
  obtain ⟨B, hB⟩ := sc_g_bdd τ t t' x x' K k
  simpa only [sq] using sc_mul_int (sc_g_int τ t t' x x' K k) (sc_g_meas τ t t' x x' K k) hB

private lemma sc_g_L1_two (τ t t' x x' : ℝ) (K k : ℕ) :
    ∫ y, |sc_g τ t t' x x' K k y| ≤ 2 := by
  calc _ ≤ ∫ y, (heatKernel (t' - k * τ) (x' - y) + heatKernel (t - k * τ) (x - y)) := by
        refine integral_mono (sc_g_int τ t t' x x' K k).abs
          ((hk_integrable _ _).add (hk_integrable _ _)) (fun y => ?_)
        have h1 := hk_nonneg (t' - k * τ) (x' - y)
        have h2 := hk_nonneg (t - k * τ) (x - y)
        simp only [sc_g]
        split_ifs <;> refine abs_le.2 ⟨?_, ?_⟩ <;> linarith
    _ ≤ _ := by
        rw [integral_add (hk_integrable _ _) (hk_integrable _ _)]
        linarith [sc_hk_int_le (t' - k * τ) x', sc_hk_int_le (t - k * τ) x]

private lemma sc_min_sqrt {a : ℝ} (ha : 0 ≤ a) : min 2 a ≤ 2 * √a := by
  have h := Real.sq_sqrt ha
  have h0 := Real.sqrt_nonneg a
  rcases le_total 1 (√a) with h1 | h1
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by nlinarith)

section
variable {τ t t' x x' : ℝ} {K k : ℕ}

private lemma sc_g_E1 (hτ : 0 < τ) (htt : t ≤ t') (hK : K * τ ≤ t) (hk : k < K) :
    ∫ y, sc_g τ t t' x x' K k y ^ 2 ≤
      2 * (1 / √(((K - k : ℕ) : ℝ) * τ) * min 2 (√(t' - t) ^ 2 / (((K - k : ℕ) : ℝ) * τ))) +
      2 * (1 / √(((K - k : ℕ) : ℝ) * τ) * min 2 (|x - x'| ^ 2 / (((K - k : ℕ) : ℝ) * τ))) := by
  have hj : (0 : ℝ) < ((K - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
  have hr0 : 0 < ((K - k : ℕ) : ℝ) * τ := by positivity
  have hr : ((K - k : ℕ) : ℝ) * τ ≤ t - k * τ := by
    rw [Nat.cast_sub hk.le]; linarith
  set r₀ := ((K - k : ℕ) : ℝ) * τ
  have hr1 : 0 < t - k * τ := hr0.trans_le hr
  have hd : 0 ≤ t' - t := by linarith
  rw [Real.sq_sqrt hd]
  have h1 := sc_E_time hr1 (show t - k * τ ≤ t' - k * τ by linarith) x'
  have h2 := sc_E_space hr1 x x'
  have e1 : t' - k * τ - (t - k * τ) = t' - t := by ring
  rw [e1] at h1
  have mono : ∀ A : ℝ, 0 ≤ A → 1 / √(t - k * τ) * min 2 (A / (t - k * τ)) ≤
      1 / √r₀ * min 2 (A / r₀) := fun A hA => by
    have : 0 ≤ min 2 (A / (t - k * τ)) := le_min (by norm_num) (by positivity)
    gcongr
  have i1 : Integrable fun y =>
      (heatKernel (t - k * τ) (x' - y) - heatKernel (t' - k * τ) (x' - y)) ^ 2 := by
    refine (sc_g_sq_int τ t t' x' x' K k).congr (ae_of_all _ fun y => ?_)
    simp only [sc_g, ite_eq_left hk]; ring
  have i2 : Integrable fun y =>
      (heatKernel (t - k * τ) (x - y) - heatKernel (t - k * τ) (x' - y)) ^ 2 := by
    refine (sc_g_sq_int τ t t x x' K k).congr (ae_of_all _ fun y => ?_)
    simp only [sc_g, ite_eq_left hk]; ring
  calc _ ≤ ∫ y, (2 * (heatKernel (t - k * τ) (x' - y) - heatKernel (t' - k * τ) (x' - y)) ^ 2 +
        2 * (heatKernel (t - k * τ) (x - y) - heatKernel (t - k * τ) (x' - y)) ^ 2) := by
        refine integral_mono (sc_g_sq_int _ _ _ _ _ _ _) ((i1.const_mul 2).add (i2.const_mul 2))
          fun y => ?_
        simp only [sc_g, ite_eq_left hk]
        nlinarith [sq_nonneg (heatKernel (t - k * τ) (x' - y) - heatKernel (t' - k * τ) (x' - y) -
          (heatKernel (t - k * τ) (x - y) - heatKernel (t - k * τ) (x' - y))),
          sq_nonneg (heatKernel (t - k * τ) (x' - y) - heatKernel (t' - k * τ) (x' - y) +
          (heatKernel (t - k * τ) (x - y) - heatKernel (t - k * τ) (x' - y)))]
    _ ≤ _ := by
        rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]
        linarith [mono _ hd, mono (|x - x'| ^ 2) (by positivity)]

private lemma sc_g_L1 (hτ : 0 < τ) (htt : t ≤ t') (hK : K * τ ≤ t) (hk : k < K) :
    ∫ y, |sc_g τ t t' x x' K k y| ≤
      2 * (√(t' - t) + |x - x'|) * (1 / √(((K - k : ℕ) : ℝ) * τ)) := by
  have hj : (0 : ℝ) < ((K - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
  have hr0 : 0 < ((K - k : ℕ) : ℝ) * τ := by positivity
  have hr : ((K - k : ℕ) : ℝ) * τ ≤ t - k * τ := by
    rw [Nat.cast_sub hk.le]; linarith
  set r₀ := ((K - k : ℕ) : ℝ) * τ
  have hr1 : 0 < t - k * τ := hr0.trans_le hr
  have hd : 0 ≤ t' - t := by linarith
  have h1 := hk_L1_time hr1 (show t - k * τ ≤ t' - k * τ by linarith) x'
  have h2 := hk_L1_space hr1 x x'
  have e1 : t' - k * τ - (t - k * τ) = t' - t := by ring
  rw [e1] at h1
  have h3 := h1.trans (sc_min_sqrt (by positivity))
  have h4 := h2.trans (min_le_right _ _)
  rw [Real.sqrt_div hd] at h3
  have h5 : 1 / √(t - k * τ) ≤ 1 / √r₀ := by gcongr
  have i1 : Integrable fun y =>
      |heatKernel (t - k * τ) (x' - y) - heatKernel (t' - k * τ) (x' - y)| :=
    ((hk_integrable (t - k * τ) x').sub (hk_integrable (t' - k * τ) x')).abs
  have i2 : Integrable fun y =>
      |heatKernel (t - k * τ) (x - y) - heatKernel (t - k * τ) (x' - y)| :=
    ((hk_integrable (t - k * τ) x).sub (hk_integrable (t - k * τ) x')).abs
  calc _ ≤ ∫ y, (|heatKernel (t - k * τ) (x' - y) - heatKernel (t' - k * τ) (x' - y)| +
        |heatKernel (t - k * τ) (x - y) - heatKernel (t - k * τ) (x' - y)|) := by
        refine integral_mono (sc_g_int _ _ _ _ _ _ _).abs (i1.add i2) fun y => ?_
        simp only [sc_g, ite_eq_left hk]
        rw [← abs_neg]
        refine le_trans (le_of_eq ?_) (abs_add_le _ _)
        congr 1; ring
    _ ≤ 2 * (√(t' - t) + |x - x'|) * (1 / √(t - k * τ)) := by
        rw [integral_add i1 i2]
        have h6 : 0 ≤ |x - x'| / √(t - k * τ) := by positivity
        have e : 2 * (√(t' - t) + |x - x'|) * (1 / √(t - k * τ)) =
          2 * (√(t' - t) / √(t - k * τ)) + 2 * (|x - x'| / √(t - k * τ)) := by ring
        linarith
    _ ≤ _ := by gcongr

private lemma sc_sum_E (hτ : 0 < τ) (htt : t ≤ t') (n : ℕ) (hK : K * τ ≤ t) (hK1 : t < (K + 1) * τ)
    (hK' : ((K + n : ℕ) : ℝ) * τ ≤ t') :
    ∑ k ∈ Finset.range (K + n), τ * ∫ y, sc_g τ t t' x x' K k y ^ 2 ≤
      34 * (√(t' - t) + |x - x'| + √τ) := by
  rw [Finset.sum_range_add]
  have hd : 0 ≤ t' - t := by linarith
  have h1 : ∑ k ∈ Finset.range K, τ * ∫ y, sc_g τ t t' x x' K k y ^ 2 ≤
      2 * (16 * √(t' - t)) + 2 * (16 * |x - x'|) := by
    refine le_trans (Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
      (sc_g_E1 hτ htt hK (Finset.mem_range.1 hk)) hτ.le) ?_
    have a1 := sc_sum2 hτ (Real.sqrt_nonneg (t' - t)) K
    have a2 := sc_sum2 hτ (abs_nonneg (x - x')) K
    refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left a1 zero_le_two)
      (mul_le_mul_of_nonneg_left a2 zero_le_two))
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∑ i ∈ Finset.range n, τ * ∫ y, sc_g τ t t' x x' K (K + i) y ^ 2 ≤ 2 * √(n * τ) := by
    refine le_trans (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (?_ : _ ≤
      1 / √(((n - i : ℕ) : ℝ) * τ)) hτ.le) (sc_sum1 hτ n)
    have hi := Finset.mem_range.1 hi
    have hj : (0 : ℝ) < ((n - i : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hi
    have hr : ((n - i : ℕ) : ℝ) * τ ≤ t' - (K + i : ℕ) * τ := by
      rw [Nat.cast_sub hi.le]; push_cast at *; linarith
    have hr0 : 0 < ((n - i : ℕ) : ℝ) * τ := by positivity
    have e : (fun y => sc_g τ t t' x x' K (K + i) y ^ 2) =
        fun y => heatKernel (t' - (K + i : ℕ) * τ) (x' - y) ^ 2 := by
      ext y; simp [sc_g]
    rw [e]
    refine (sc_E_one (hr0.trans_le hr) x').trans ?_
    gcongr
  have h3 : √(n * τ) ≤ √(t' - t) + √τ := by
    have a1 := Real.sqrt_nonneg (t' - t)
    have a2 := Real.sqrt_nonneg τ
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    push_cast at hK'
    nlinarith [Real.sq_sqrt hd, Real.sq_sqrt hτ.le, mul_nonneg a1 a2]
  have h4 := Real.sqrt_nonneg τ
  have h5 := abs_nonneg (x - x')
  linarith

private lemma sc_sum_L (hτ : 0 < τ) (hτ1 : τ ≤ 1) (h0 : 0 ≤ t) (htt : t ≤ t') {T : ℝ} (hT : t' ≤ T)
    (n : ℕ) (hK : K * τ ≤ t) (hK1 : t < (K + 1) * τ) (hK' : ((K + n : ℕ) : ℝ) * τ ≤ t') :
    ∑ k ∈ Finset.range (K + n), τ * ∫ y, |sc_g τ t t' x x' K k y| ≤
      (5 * √T + 1) * (√(t' - t) + |x - x'| + √τ) := by
  rw [Finset.sum_range_add]
  have hd : 0 ≤ t' - t := by linarith
  have h1 : ∑ k ∈ Finset.range K, τ * ∫ y, |sc_g τ t t' x x' K k y| ≤
      2 * (√(t' - t) + |x - x'|) * (2 * √T) := by
    refine le_trans (Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
      (sc_g_L1 hτ htt hK (Finset.mem_range.1 hk)) hτ.le) ?_
    have a1 := (sc_sum1 hτ K).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (show K * τ ≤ T by linarith)) zero_le_two)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left a1
      (show 0 ≤ 2 * (√(t' - t) + |x - x'|) by positivity))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∑ i ∈ Finset.range n, τ * ∫ y, |sc_g τ t t' x x' K (K + i) y| ≤ n * τ := by
    refine le_trans (Finset.sum_le_sum (g := fun _ => τ * 1) fun i _ =>
      mul_le_mul_of_nonneg_left ?_ hτ.le) (by simp)
    have e : (fun y => |sc_g τ t t' x x' K (K + i) y|) =
        fun y => heatKernel (t' - (K + i : ℕ) * τ) (x' - y) := by
      ext y; simp [sc_g, abs_of_nonneg (hk_nonneg _ _)]
    rw [e]
    exact sc_hk_int_le _ _
  have h3 : (n : ℝ) * τ ≤ √(t' - t) * √T + √τ := by
    have a1 : t' - t ≤ √(t' - t) * √T := by
      calc t' - t = √(t' - t) * √(t' - t) := (Real.mul_self_sqrt hd).symm
        _ ≤ _ := by gcongr; linarith
    have a2 : τ ≤ √τ := Real.le_sqrt_of_sq_le (by nlinarith)
    push_cast at hK'; linarith
  have h4 := Real.sqrt_nonneg τ
  have h5 := abs_nonneg (x - x')
  have h6 := Real.sqrt_nonneg T
  have h7 := Real.sqrt_nonneg (t' - t)
  nlinarith [mul_nonneg h6 h4, mul_nonneg h6 h5, mul_nonneg h6 h7]
end

private lemma sc_cell_vol {p : Par} (i : ℤ) :
    volume (cell p i) = ENNReal.ofReal p.h := by
  rw [cell, Real.volume_Ioc]; congr 1; ring

private lemma sc_cell_cs {p : Par} (hh : 0 < p.h) (i : ℤ) {φ : ℝ → ℝ} (hφ : Integrable φ)
    (hφ2 : Integrable (fun y => φ y ^ 2)) :
    ((1 / p.h) * ∫ y in cell p i, φ y) ^ 2 * p.h ≤ ∫ y in cell p i, φ y ^ 2 := by
  set c := (1 / p.h) * ∫ y in cell p i, φ y with hc
  have hfin : volume (cell p i) < ⊤ := by rw [sc_cell_vol]; exact ENNReal.ofReal_lt_top
  have hcI : IntegrableOn (fun _ : ℝ => c ^ 2) (cell p i) := integrableOn_const hfin.ne
  have h1 : ∫ y in cell p i, (2 * c * φ y - c ^ 2) ≤ ∫ y in cell p i, φ y ^ 2 := by
    refine integral_mono ((hφ.integrableOn.const_mul _).sub hcI) hφ2.integrableOn fun y => ?_
    simp only
    nlinarith [sq_nonneg (φ y - c)]
  rw [integral_sub (hφ.integrableOn.const_mul _) hcI, integral_const_mul, setIntegral_const,
    measureReal_def, sc_cell_vol, ENNReal.toReal_ofReal hh.le, smul_eq_mul] at h1
  have h2 : ∫ y in cell p i, φ y = c * p.h := by rw [hc]; field_simp
  rw [h2] at h1
  nlinarith

private lemma sc_cells {p : Par} (hh : 0 ≤ p.h) {φ : ℝ → ℝ} (hφ : Integrable φ)
    (h0 : ∀ y, 0 ≤ φ y) : ∑ i ∈ box p, ∫ y in cell p i, φ y ≤ ∫ y, φ y := by
  rw [← integral_biUnion_finset (s := cell p) (box p) (fun i _ => measurableSet_Ioc) ?_
    (fun i _ => hφ.integrableOn)]
  · exact setIntegral_le_integral hφ (ae_of_all _ h0)
  · have key : ∀ i j : ℤ, i < j → Disjoint (cell p i) (cell p j) := fun i j hij => by
      refine Set.disjoint_left.2 fun y h1 h2 => ?_
      have : ((i : ℝ) + 1) * p.h ≤ j * p.h := by
        gcongr; exact_mod_cast hij
      exact absurd (h1.2.trans this) (not_le.2 h2.1)
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm

private lemma sc_meas {Ω' : Type*} [MeasurableSpace Ω'] {g φ : ℝ → ℝ} (hg : Measurable g)
    (hφ : Measurable φ) {s : ℝ → Ω' → ℝ} (hs : Measurable fun q : ℝ × Ω' => s q.1 q.2) (S : Set ℝ) :
    Measurable (fun ω => ∫ y in S, g y * φ (s y ω)) := by
  have : StronglyMeasurable (Function.uncurry fun (y : ℝ) (ω : Ω') => g y * φ (s y ω)) :=
    ((hg.comp measurable_fst).mul (hφ.comp hs)).stronglyMeasurable
  exact this.integral_prod_left.measurable

private lemma sc_cm {Ω' : Type*} [MeasurableSpace Ω'] {φ : Ω' → ℝ} (h : Measurable φ) (c : ℝ) :
    Measurable (fun ω => c * φ ω) := h.const_mul c

private lemma sc_sg_meas (κ : ℝ) : Measurable (sg κ) := by
  unfold sg wfNoise
  fun_prop

private lemma sc_split (K n : ℕ) (A B G : ℕ → ℝ) (h1 : ∀ k < K, G k = A k - B k)
    (h2 : ∀ k, K ≤ k → G k = A k) :
    ∑ k ∈ Finset.range (K + n), A k - ∑ k ∈ Finset.range K, B k =
      ∑ k ∈ Finset.range (K + n), G k := by
  rw [Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_congr rfl fun k hk => h1 k (Finset.mem_range.1 hk), Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun k _ => h2 (K + k) (Nat.le_add_right _ _)]
  ring

private lemma sc_pow_exp (z : ℝ) :
    z ^ 16 ≤ (Nat.factorial 16 : ℝ) * (Real.exp z + Real.exp (-z)) := by
  have h := Real.pow_div_factorial_le_exp |z| (abs_nonneg z) 16
  rw [div_le_iff₀ (by positivity), Even.pow_abs (by decide)] at h
  have h1 : Real.exp |z| ≤ Real.exp z + Real.exp (-z) := by
    rcases abs_cases z with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
      linarith [Real.exp_pos z, Real.exp_pos (-z)]
  calc z ^ 16 ≤ Real.exp |z| * (Nat.factorial 16 : ℝ) := h
    _ ≤ _ := by rw [mul_comm]; gcongr

private lemma sc_add_pow (a b : ℝ) : (a + b) ^ 16 ≤ 2 ^ 15 * (a ^ 16 + b ^ 16) := by
  have h : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := fun u v => by
    nlinarith [sq_nonneg (u - v)]
  have h1 := h a b
  have h2 := h (a ^ 2) (b ^ 2)
  have h3 := h (a ^ 4) (b ^ 4)
  have h4 := h (a ^ 8) (b ^ 8)
  calc (a + b) ^ 16 = (((a + b) ^ 2) ^ 2) ^ 4 := by ring
    _ ≤ ((2 * (a ^ 2 + b ^ 2)) ^ 2) ^ 4 := by gcongr
    _ = 2 ^ 8 * (((a ^ 2 + b ^ 2) ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ 2 ^ 8 * ((2 * ((a ^ 2) ^ 2 + (b ^ 2) ^ 2)) ^ 2) ^ 2 := by gcongr
    _ = 2 ^ 12 * ((a ^ 4 + b ^ 4) ^ 2) ^ 2 := by ring
    _ ≤ 2 ^ 12 * (2 * ((a ^ 4) ^ 2 + (b ^ 4) ^ 2)) ^ 2 := by gcongr
    _ = 2 ^ 14 * (a ^ 8 + b ^ 8) ^ 2 := by ring
    _ ≤ 2 ^ 14 * (2 * ((a ^ 8) ^ 2 + (b ^ 8) ^ 2)) := by gcongr
    _ = _ := by ring

/-- moments of a sum with a bounded part and a sub-Gaussian part -/
private lemma sc_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D N : Ω → ℝ} {l A V : ℝ} (hV : 0 < V) (hl : l ^ 2 * V = 1) (hD : ∀ ω, D ω ^ 16 ≤ A)
    (h1 : Integrable (fun ω => Real.exp (l * N ω)) P)
    (h2 : ∫ ω, Real.exp (l * N ω) ∂P ≤ Real.exp (1 / 2))
    (h3 : Integrable (fun ω => Real.exp (-(l * N ω))) P)
    (h4 : ∫ ω, Real.exp (-(l * N ω)) ∂P ≤ Real.exp (1 / 2)) :
    ∫ ω, (D ω + N ω) ^ 16 ∂P ≤
      2 ^ 15 * (A + V ^ 8 * ((Nat.factorial 16 : ℝ) * (2 * Real.exp (1 / 2)))) := by
  have hle : ∀ ω, (D ω + N ω) ^ 16 ≤ 2 ^ 15 * (A + V ^ 8 * ((Nat.factorial 16 : ℝ) *
      (Real.exp (l * N ω) + Real.exp (-(l * N ω))))) := fun ω => by
    refine (sc_add_pow _ _).trans ?_
    have e : N ω ^ 16 = V ^ 8 * (l * N ω) ^ 16 := by
      calc N ω ^ 16 = (l ^ 2 * V) ^ 8 * N ω ^ 16 := by rw [hl]; ring
        _ = _ := by ring
    rw [e]
    gcongr
    · exact hD ω
    · exact sc_pow_exp _
  have hi : Integrable (fun ω => V ^ 8 * ((Nat.factorial 16 : ℝ) *
      (Real.exp (l * N ω) + Real.exp (-(l * N ω))))) P := ((h1.add h3).const_mul _).const_mul _
  have hi' : Integrable (fun ω => A + V ^ 8 * ((Nat.factorial 16 : ℝ) *
      (Real.exp (l * N ω) + Real.exp (-(l * N ω))))) P := (integrable_const A).add hi
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity)
    (hi'.const_mul _) (ae_of_all _ hle)).trans ?_
  rw [integral_const_mul, integral_add (integrable_const A) hi, integral_const_mul,
    integral_const_mul, integral_add h1 h3]
  simp only [integral_const, probReal_univ, one_smul]
  gcongr
  linarith

/-- the ordered case -/
private lemma sc_ordered {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ} (hw : IsWN w) {Cb : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) {β : ℝ → ℝ} {Lp : ℝ} (hβ : Continuous β)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) (h0 : 0 ≤ β 0)
    (h1 : β 1 ≤ 0) (hb : ∀ z ∈ Icc (0 : ℝ) 1, |β z| ≤ Cb) {p : Par} (hp : p.Ok Lp) {T : ℝ}
    {t t' : ℝ≥0} (x x' : ℝ) (htt : (t : ℝ) ≤ t') (hT : (t' : ℝ) ≤ T) :
    ∫ ω, ((uu w p f β t' x' ω - ha t' f x') - (uu w p f β t x ω - ha t f x)) ^ 16 ∂gI ≤
      2 ^ 15 * ((2 * Cb * T) ^ 8 * (Cb * (5 * √T + 1)) ^ 8 +
        34 ^ 8 * ((Nat.factorial 16 : ℝ) * (2 * Real.exp (1 / 2)))) *
        (√((t' : ℝ) - t) + |x - x'| + √p.τ) ^ 8 := by
  have hτ := hp.τ_pos
  have hh := hp.h_pos
  have hCb : 0 ≤ Cb := (abs_nonneg _).trans (hb 0 ⟨le_rfl, zero_le_one⟩)
  have ht0 : (0 : ℝ) ≤ t := t.2
  have hT0 : 0 ≤ T := by linarith
  obtain ⟨n, hn⟩ : ∃ n, ⌊(t' : ℝ) / p.τ⌋₊ = ⌊(t : ℝ) / p.τ⌋₊ + n :=
    Nat.exists_eq_add_of_le (Nat.floor_le_floor (by gcongr))
  have hK : (⌊(t : ℝ) / p.τ⌋₊ : ℝ) * p.τ ≤ t :=
    (le_div_iff₀ hτ).1 (Nat.floor_le (by positivity))
  have hK1 : (t : ℝ) < ((⌊(t : ℝ) / p.τ⌋₊ : ℝ) + 1) * p.τ :=
    (div_lt_iff₀ hτ).1 (Nat.lt_floor_add_one _)
  have hK' : ((⌊(t : ℝ) / p.τ⌋₊ + n : ℕ) : ℝ) * p.τ ≤ t' := by
    rw [← hn]; exact (le_div_iff₀ hτ).1 (Nat.floor_le (by positivity))
  have hsum := fun ω => uu_sum hw hf hfm hβ hL h0 h1 hp t x ω
  have hsum' := fun ω => uu_sum hw hf hfm hβ hL h0 h1 hp t' x' ω
  rw [hn] at hsum'
  set K := ⌊(t : ℝ) / p.τ⌋₊
  have hst := fun k y ω => st_mem (w := w) hf hfm hβ hL h0 h1 hp k y ω
  have hstm := fun k => st_meas hw hf hβ hp k
  set S := st w p f β
  set d := √((t' : ℝ) - t) + |x - x'| + √p.τ
  have hd : 0 < d := by have := Real.sqrt_pos.2 hτ; positivity
  set g := sc_g p.τ t t' x x' K with hg
  have hgi : ∀ k, Integrable (g k) := fun k => sc_g_int _ _ _ _ _ _ _
  have hE : ∑ k ∈ Finset.range (K + n), p.τ * ∫ y, g k y ^ 2 ≤ 34 * d :=
    sc_sum_E hτ htt n hK hK1 hK'
  have hLL : ∑ k ∈ Finset.range (K + n), p.τ * ∫ y, |g k y| ≤ (5 * √T + 1) * d :=
    sc_sum_L hτ hp.τ_le ht0 htt hT n hK hK1 hK'
  have hL2 : ∑ k ∈ Finset.range (K + n), p.τ * ∫ y, |g k y| ≤ 2 * T := by
    refine le_trans (Finset.sum_le_sum (g := fun _ => p.τ * 2) fun k _ =>
      mul_le_mul_of_nonneg_left (sc_g_L1_two _ _ _ _ _ _ _) hτ.le) ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  have hslice : ∀ k ω, Measurable fun y => S k y ω := fun k ω =>
    (hstm k).comp (measurable_id.prodMk measurable_const)
  have hsg : ∀ k y ω, |sg p.κ (S k y ω)| ≤ 1 := fun k y ω => by
    rw [abs_of_nonneg (sg_nonneg hp.κ_nonneg (hst k y ω))]
    linarith [(sg_le (κ := p.κ) (hst k y ω)).2]
  set D : (ℕ → ℝ) → ℝ := fun ω => ∑ k ∈ Finset.range (K + n), p.τ * ∫ y, g k y * β (S k y ω)
  set a : ℕ → ℤ → (ℕ → ℝ) → ℝ := fun k i ω =>
    (1 / p.h) * ∫ y in cell p i, g k y * sg p.κ (S k y ω) with ha'
  set N : (ℕ → ℝ) → ℝ := fun ω => ∑ k ∈ Finset.range (K + n), ∑ i ∈ box p,
    a k i ω * clip p.lev (w (tcell p k i) ω) with hN
  have hdec : ∀ ω, (uu w p f β t' x' ω - ha t' f x') - (uu w p f β t x ω - ha t f x) =
      D ω + N ω := fun ω => by
    rw [hsum, hsum']
    have hi : ∀ (φ : ℝ → ℝ) (B : ℝ), Measurable φ → (∀ k y, |φ (S k y ω)| ≤ B) → ∀ k s z,
        Integrable fun y => heatKernel s (z - y) * φ (S k y ω) := fun φ B hφ hB k s z =>
      sc_mul_int (hk_integrable s z) (hφ.comp (hslice k ω)) (hB k)
    have i1 := hi β Cb hβ.measurable fun k y => hb _ (hst k y ω)
    have i2 := hi (sg p.κ) 1 (sc_sg_meas _) fun k y => hsg k y ω
    have e1 := sc_split K n (fun k => p.τ * ∫ y, heatKernel (t' - k * p.τ) (x' - y) * β (S k y ω))
      (fun k => p.τ * ∫ y, heatKernel (t - k * p.τ) (x - y) * β (S k y ω))
      (fun k => p.τ * ∫ y, g k y * β (S k y ω)) (fun k hk => by
        rw [← mul_sub, ← integral_sub (i1 _ _ _) (i1 _ _ _)]
        simp only [hg, sc_g, ite_eq_left hk, sub_mul]) (fun k hk => by
        simp only [hg, sc_g, ite_eq_right (not_lt.2 hk), sub_zero])
    have e2 := sc_split K n (fun k => ∑ i ∈ box p, ((1 / p.h) * ∫ y in cell p i,
        heatKernel (t' - k * p.τ) (x' - y) * sg p.κ (S k y ω)) * clip p.lev (w (tcell p k i) ω))
      (fun k => ∑ i ∈ box p, ((1 / p.h) * ∫ y in cell p i,
        heatKernel (t - k * p.τ) (x - y) * sg p.κ (S k y ω)) * clip p.lev (w (tcell p k i) ω))
      (fun k => ∑ i ∈ box p, a k i ω * clip p.lev (w (tcell p k i) ω)) (fun k hk => by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sub_mul, ← mul_sub, ← integral_sub (i2 _ _ _).integrableOn (i2 _ _ _).integrableOn]
        simp only [ha', hg, sc_g, ite_eq_left hk, sub_mul]) (fun k hk => by
        simp only [ha', hg, sc_g, ite_eq_right (not_lt.2 hk), sub_zero])
    simp only [D, hN]
    rw [← e1, ← e2]
    ring
  simp_rw [hdec]
  have hDb : ∀ ω, |D ω| ≤ Cb * ∑ k ∈ Finset.range (K + n), p.τ * ∫ y, |g k y| := fun ω => by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_pos hτ, mul_left_comm]
    gcongr
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (ae_of_all _ fun y => abs_nonneg _) ((hgi k).abs.const_mul _) (ae_of_all _ fun y => ?_))
    simp only [abs_mul]
    rw [mul_comm]
    gcongr
    exact hb _ (hst k y ω)
  have hD : ∀ ω, D ω ^ 16 ≤ (2 * Cb * T) ^ 8 * (Cb * (5 * √T + 1) * d) ^ 8 := fun ω => by
    have a1 : |D ω| ≤ 2 * Cb * T := (hDb ω).trans (by nlinarith)
    have a2 : |D ω| ≤ Cb * (5 * √T + 1) * d := (hDb ω).trans (by
      rw [mul_assoc]; gcongr)
    calc D ω ^ 16 = |D ω| ^ 8 * |D ω| ^ 8 := by
          rw [← pow_add, Even.pow_abs (by decide)]
      _ ≤ _ := by gcongr
  obtain ⟨F, hF, hF'⟩ := exists_filtration hw
  have hVpos : 0 < 34 * d := by positivity
  have hab : ∀ k i ω, |a k i ω| ≤ 1 / p.h * 2 := fun k i ω => by
    simp only [ha']
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / p.h)]
    gcongr
    refine abs_integral_le_integral_abs.trans (le_trans (integral_mono_of_nonneg
      (ae_of_all _ fun y => abs_nonneg _) (hgi k).abs.integrableOn (ae_of_all _ fun y => ?_))
      ((setIntegral_le_integral (hgi k).abs (ae_of_all _ fun y => abs_nonneg _)).trans
        (sc_g_L1_two _ _ _ _ _ _ _)))
    simp only [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hsg k y ω)
  have hV : ∀ ω, ∑ k ∈ Finset.range (K + n), ∑ i ∈ box p, a k i ω ^ 2 * (p.τ * p.h) ≤ 34 * d :=
      fun ω => by
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) hE
    obtain ⟨B, hB⟩ := sc_g_bdd p.τ t t' x x' K k
    have i1 : Integrable fun y => g k y * sg p.κ (S k y ω) :=
      sc_mul_int (hgi k) ((sc_sg_meas _).comp (hslice k ω)) (fun y => hsg k y ω)
    have i2 : Integrable fun y => (g k y * sg p.κ (S k y ω)) ^ 2 := by
      have hm : Measurable fun y => g k y * sg p.κ (S k y ω) :=
        (sc_g_meas _ _ _ _ _ _ _).mul ((sc_sg_meas p.κ).comp (hslice k ω))
      simpa only [sq] using sc_mul_int i1 hm (B := B) (fun y => by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hsg k y ω)).trans (hB y))
    calc ∑ i ∈ box p, a k i ω ^ 2 * (p.τ * p.h)
        = p.τ * ∑ i ∈ box p, a k i ω ^ 2 * p.h := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ p.τ * ∑ i ∈ box p, ∫ y in cell p i, (g k y * sg p.κ (S k y ω)) ^ 2 := by
          gcongr with i _
          exact sc_cell_cs hh i i1 i2
      _ ≤ p.τ * ∫ y, (g k y * sg p.κ (S k y ω)) ^ 2 := by
          gcongr
          exact sc_cells hh.le i2 fun y => sq_nonneg _
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono i2 (sc_g_sq_int _ _ _ _ _ _ _) fun y => ?_) hτ.le
          simp only [mul_pow]
          refine mul_le_of_le_one_right (sq_nonneg _) ?_
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hsg k y ω)
  have ham : ∀ (k : ℕ) (i : ℤ) (s : ℝ≥0), (s : ℝ) = (k : ℝ) * p.τ → Measurable[F s] (a k i) :=
      fun k i s hs => by
    have := @sc_meas _ (F s) _ _ (sc_g_meas p.τ t t' x x' K k) (sc_sg_meas p.κ) (S k)
      (st_adapted hw hF hf hβ hp k s hs.ge) (cell p i)
    exact @sc_cm _ (F s) _ this _
  have key : ∀ l : ℝ, l ^ 2 * (34 * d) = 1 →
      Integrable (fun ω => Real.exp (l * N ω)) gI ∧
      ∫ ω, Real.exp (l * N ω) ∂gI ≤ Real.exp (1 / 2) := fun l hl => by
    have := (hF' p Lp hp (K + n) (fun k i ω => l * a k i ω)
      (fun k i s hs => @sc_cm _ (F s) _ (ham k i s hs) l)
      ⟨|l| * (1 / p.h * 2), fun k i ω => by rw [abs_mul]; gcongr; exact hab k i ω⟩).1 1
      (fun ω => by
        calc _ = l ^ 2 * ∑ k ∈ Finset.range (K + n), ∑ i ∈ box p, a k i ω ^ 2 * (p.τ * p.h) := by
              simp only [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
          _ ≤ l ^ 2 * (34 * d) := by gcongr; exact hV ω
          _ = 1 := hl)
    have e : ∀ ω, ∑ k ∈ Finset.range (K + n), ∑ i ∈ box p,
        l * a k i ω * clip p.lev (w (tcell p k i) ω) = l * N ω := fun ω => by
      simp only [hN, Finset.mul_sum, mul_assoc]
    simpa only [e] using this
  have hl : (√(34 * d))⁻¹ ^ 2 * (34 * d) = 1 := by
    rw [inv_pow, Real.sq_sqrt hVpos.le, inv_mul_cancel₀ hVpos.ne']
  have k1 := key _ hl
  have k2 := key (-(√(34 * d))⁻¹) (by rw [neg_sq]; exact hl)
  simp only [neg_mul] at k2
  have : IsProbabilityMeasure gI := by unfold gI; infer_instance
  refine (sc_moment hVpos hl hD k1.1 k1.2 k2.1 k2.2).trans (le_of_eq ?_)
  ring

private theorem scheme_mod {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ} (hw : IsWN w) (Cb : ℝ) : ∃ C : ℝ → ℝ,
    ∀ (f : ℝ → ℝ), Continuous f → (∀ x, f x ∈ Icc (0 : ℝ) 1) → ∀ (β : ℝ → ℝ) (Lp : ℝ),
      Continuous β →
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) → 0 ≤ β 0 → β 1 ≤ 0 →
      (∀ z ∈ Icc (0 : ℝ) 1, |β z| ≤ Cb) → ∀ p : Par, p.Ok Lp →
      ∀ (T : ℝ) (t t' : ℝ≥0) (x x' : ℝ), (t : ℝ) ≤ T → (t' : ℝ) ≤ T →
        ∫ ω, ((uu w p f β t x ω - ha t f x) - (uu w p f β t' x' ω - ha t' f x')) ^ 16 ∂gI ≤
          C T * (Real.sqrt |(t : ℝ) - t'| + |x - x'| + Real.sqrt p.τ) ^ 8 := by
  refine ⟨fun T => 2 ^ 15 * ((2 * Cb * T) ^ 8 * (Cb * (5 * √T + 1)) ^ 8 +
        34 ^ 8 * ((Nat.factorial 16 : ℝ) * (2 * Real.exp (1 / 2)))), ?_⟩
  intro f hf hfm β Lp hβ hL h0 h1 hb p hp T t t' x x' ht ht'
  rcases le_total (t : ℝ) t' with h | h
  · have := sc_ordered hw hf hfm hβ hL h0 h1 hb hp x x' h ht'
    rw [abs_sub_comm (t : ℝ), abs_of_nonneg (sub_nonneg.2 h)]
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => ?_))) this
    simp only
    rw [← neg_sub, Even.neg_pow (by decide)]
  · have := sc_ordered hw hf hfm hβ hL h0 h1 hb hp x' x h ht
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm x x']
    exact this

/-! ### The scheme solves the equation approximately -/

section SD
private instance sd_prob : IsProbabilityMeasure gI := by unfold gI; infer_instance
private theorem par_ok (Lp : ℝ) (n : ℕ) : (par Lp n).Ok Lp := by
  have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
  have hN0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hd : 0 < 1 + 2 * |Lp| := by positivity
  have h6 : ((n : ℝ) + 1) ^ (-6 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ hN (by norm_num)
  have h60 : 0 < ((n : ℝ) + 1) ^ (-6 : ℤ) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [par]; positivity
  · simp only [par]
    rw [div_le_one hd]; linarith [abs_nonneg Lp]
  · simp only [par]; positivity
  · simp only [par]; positivity
  · simp only [par]; positivity
  · simp only [par]
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    nlinarith [abs_nonneg Lp, le_abs_self Lp, mul_le_mul_of_nonneg_left (le_abs_self Lp) h60.le,
      mul_le_mul_of_nonneg_right h6 (abs_nonneg Lp)]
  · simp only [par]
    apply le_of_eq
    field_simp
private lemma sd_h_lim (Lp : ℝ) : Tendsto (fun n => (par Lp n).h) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat
private lemma sd_tau_h (Lp : ℝ) (n : ℕ) : (par Lp n).τ ≤ (par Lp n).h := by
  have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
  have h1 : ((n : ℝ) + 1) ^ (-6 : ℤ) ≤ ((n : ℝ) + 1) ^ (-1 : ℤ) :=
    zpow_le_zpow_right₀ hN (by norm_num)
  have h60 : 0 < ((n : ℝ) + 1) ^ (-6 : ℤ) := by positivity
  simp only [par]
  calc _ ≤ ((n : ℝ) + 1) ^ (-6 : ℤ) := div_le_self h60.le (by linarith [abs_nonneg Lp])
    _ ≤ _ := by rw [one_div, ← zpow_neg_one]; exact h1
private lemma sd_tau_lim (Lp : ℝ) : Tendsto (fun n => (par Lp n).τ) atTop (𝓝 0) :=
  squeeze_zero (fun n => (par_ok Lp n).τ_pos.le) (sd_tau_h Lp) (sd_h_lim Lp)
private lemma sd_modc {φ : ℝ → ℝ} (hφ : Continuous φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, 0 ≤ K ∧ ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |φ a - φ b| ≤ ε + K * (a - b) ^ 16 := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hφ.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) 1) hφ.continuousOn) ε hε
  refine ⟨2 * B / δ ^ 16, by positivity, fun a ha b hb => ?_⟩
  have h16 : 0 ≤ (a - b) ^ 16 := Even.pow_nonneg (by decide) _
  rcases lt_or_ge |a - b| δ with hd | hd
  · have := (h a ha b hb hd).le
    rw [Real.dist_eq] at this
    have : 0 ≤ 2 * B / δ ^ 16 * (a - b) ^ 16 := by positivity
    linarith
  · have h1 : δ ^ 16 ≤ (a - b) ^ 16 := by
      rw [← Even.pow_abs (by decide : Even 16) (a - b)]; exact pow_le_pow_left₀ hδ.le hd 16
    have h2 : 2 * B ≤ 2 * B / δ ^ 16 * (a - b) ^ 16 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 := abs_sub (φ a) (φ b)
    have h4 := hB a ha
    have h5 := hB b hb
    rw [Real.norm_eq_abs] at h4 h5
    linarith
private lemma sd_ker_ev {a : ℝ} (ha : 0 < a) (z : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ r z',
    |r - a| ≤ δ → |z' - z| ≤ δ → |heatKernel r z' - heatKernel a z| ≤ ε := by
  have h := hk_contOn.continuousAt (x := (a, z))
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ha, trivial⟩)
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 h ε hε
  refine ⟨δ / 2, by positivity, fun r z' hr hz => ?_⟩
  have := hd (x := (r, z')) (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt (by linarith) (by linarith))
  exact this.le
private lemma sd_ker_dom {a r z z' : ℝ} (ha : 0 < a) (h1 : a ≤ r) (h2 : r ≤ 2 * a)
    (hh : (z' - z) ^ 2 ≤ a) : heatKernel r z' ≤ 4 * heatKernel (4 * a) z := by
  have hr : 0 < r := ha.trans_le h1
  unfold heatKernel
  rw [ite_eq_right hr.ne', ite_eq_right (by positivity)]
  have hs : Real.sqrt (2 * Real.pi * (4 * a)) = 2 * Real.sqrt (2 * Real.pi * a) := by
    rw [show 2 * Real.pi * (4 * a) = 2 ^ 2 * (2 * Real.pi * a) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hq : 0 < Real.sqrt (2 * Real.pi * a) := by positivity
  have he : Real.exp (-z' ^ 2 / (2 * r)) ≤ 2 * Real.exp (-z ^ 2 / (2 * (4 * a))) := by
    have e1 : -z' ^ 2 / (2 * r) ≤ -z ^ 2 / (2 * (4 * a)) + 1 / 4 := by
      have : -z' ^ 2 / (2 * r) ≤ -z' ^ 2 / (4 * a) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      refine this.trans ?_
      rw [show -z ^ 2 / (2 * (4 * a)) + 1 / 4 = (-z ^ 2 / 2 + a) / (4 * a) by field_simp]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg (z' - z), sq_nonneg (z' - z + z')]
    have e2 : Real.exp (1 / 4) ≤ 2 := by
      have := Real.add_one_le_exp (-(1 / 4) : ℝ)
      rw [Real.exp_neg] at this
      have hp := Real.exp_pos (1 / 4)
      have h3 : (3 / 4 : ℝ) * Real.exp (1 / 4) ≤ 1 := by
        calc _ ≤ (Real.exp (1 / 4))⁻¹ * Real.exp (1 / 4) :=
              mul_le_mul_of_nonneg_right (by linarith) hp.le
          _ = 1 := inv_mul_cancel₀ hp.ne'
      linarith
    calc _ ≤ Real.exp (-z ^ 2 / (2 * (4 * a)) + 1 / 4) := Real.exp_le_exp.2 e1
      _ = Real.exp (1 / 4) * Real.exp (-z ^ 2 / (2 * (4 * a))) := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le
  rw [hs]
  calc _ ≤ 2 * Real.exp (-z ^ 2 / (2 * (4 * a))) / Real.sqrt (2 * Real.pi * a) :=
        div_le_div₀ (by positivity) he hq (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
    _ = _ := by field_simp; norm_num
private lemma sd_dct (t : ℝ) (Φ : ℕ → ℝ × ℝ → ℝ≥0∞) (hm : ∀ n, Measurable (Φ n)) (b1 : ℝ → ℝ≥0∞)
    (hb1 : ∫⁻ s in Ioo 0 t, b1 s ≠ ⊤) (hfib : ∀ n, ∀ s ∈ Ioo 0 t, ∫⁻ y, Φ n (s, y) ≤ b1 s)
    (G : ℝ → ℝ → ℝ≥0∞) (hG : ∀ s ∈ Ioo 0 t, ∫⁻ y, G s y ≠ ⊤)
    (hdom : ∀ s ∈ Ioo 0 t, ∀ᶠ n in atTop, ∀ y, Φ n (s, y) ≤ G s y)
    (hpt : ∀ s ∈ Ioo 0 t, ∀ y, Tendsto (fun n => Φ n (s, y)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ p in Ioo 0 t ×ˢ univ, Φ n p) atTop (𝓝 0) := by
  have e : ∀ n, ∫⁻ p in Ioo 0 t ×ˢ univ, Φ n p = ∫⁻ s in Ioo 0 t, ∫⁻ y, Φ n (s, y) := fun n => by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ (hm n).aemeasurable]
  simp_rw [e]
  have := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (Ioo 0 t))
    (F := fun n s => ∫⁻ y, Φ n (s, y)) (f := fun _ => 0) b1
    (fun n => (hm n).lintegral_prod_right') (fun n => by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using hfib n s hs) hb1 (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have h2 := tendsto_lintegral_filter_of_dominated_convergence (μ := volume)
        (F := fun n y => Φ n (s, y)) (f := fun _ => 0) (l := atTop) (G s)
        (Eventually.of_forall fun n => (hm n).comp measurable_prodMk_left)
        ((hdom s hs).mono fun n hn => Eventually.of_forall hn) (hG s hs)
        (Eventually.of_forall (hpt s hs))
      simpa using h2)
  simpa using this
private lemma sd_elem {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → ℝ))} (p : Par)
    (hτ : 0 < p.τ) (_hh : 0 < p.h) (S : Finset (ℕ × ℤ)) (a : ℕ → ℤ → (ℕ → ℝ) → ℝ)
    (ham : ∀ (k : ℕ) (i : ℤ) (t : ℝ≥0), (t : ℝ) = (k : ℝ) * p.τ → Measurable[F t] (a k i)) (A : ℝ)
    (hA : ∀ k i ω, |a k i ω| ≤ A) : ∃ E : WalshElementary F,
      (∀ q ω, E.toProcess q ω =
        ∑ c ∈ S, a c.1 c.2 ω * (tcell p c.1 c.2).indicator (fun _ => 1) q) ∧
      ∀ (W : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ) ω, E.integral W ω =
        ∑ c ∈ S, a c.1 c.2 ω * W (tcell p c.1 c.2) ω := by
  let e := S.equivFin
  refine ⟨⟨S.card, fun j => ⟨(e.symm j).1.1 * p.τ, by positivity⟩,
    fun j => ⟨((e.symm j).1.1 + 1) * p.τ, by positivity⟩, fun j => ?_,
        fun j => cell p (e.symm j).1.2,
    fun j => measurableSet_Ioc, fun j => measure_Ioc_lt_top,
        fun j => a (e.symm j).1.1 (e.symm j).1.2,
    fun j => ?_, fun j => ⟨A, hA _ _⟩⟩, fun q ω => ?_, fun W ω => ?_⟩
  · exact Subtype.mk_le_mk.2 (mul_le_mul_of_nonneg_right (by linarith) hτ.le)
  · exact (ham _ _ _ rfl).stronglyMeasurable
  · rw [← Finset.sum_coe_sort S]
    exact Equiv.sum_comp e.symm (fun c : S => a c.1.1 c.1.2 ω *
      (tcell p c.1.1 c.1.2).indicator (fun _ => (1 : ℝ)) q)
  · rw [← Finset.sum_coe_sort S]
    exact Equiv.sum_comp e.symm (fun c : S => a c.1.1 c.1.2 ω * W (tcell p c.1.1 c.1.2) ω)
private lemma sd_exk {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs : 0 < s) :
    ∃ k : ℕ, s ∈ Ioc (k * τ) ((k + 1) * τ) := by
  have h1 : 0 < s / τ := by positivity
  have h2 : 1 ≤ ⌈s / τ⌉₊ := Nat.one_le_ceil_iff.2 h1
  refine ⟨⌈s / τ⌉₊ - 1, ?_, ?_⟩
  · rw [← lt_div_iff₀ hτ]
    have := Nat.ceil_lt_add_one h1.le
    push_cast [Nat.cast_sub h2]; linarith
  · rw [← div_le_iff₀ hτ]
    have := Nat.le_ceil (s / τ)
    push_cast [Nat.cast_sub h2]; linarith
private lemma sd_exi {h : ℝ} (hh : 0 < h) (y : ℝ) : ∃ i : ℤ, y ∈ Ioc (i * h) ((i + 1) * h) := by
  refine ⟨⌈y / h⌉ - 1, ?_, ?_⟩
  · rw [← lt_div_iff₀ hh]
    have := Int.ceil_lt_add_one (y / h)
    push_cast; linarith
  · rw [← div_le_iff₀ hh]
    have := Int.le_ceil (y / h)
    push_cast; linarith
private lemma sd_uniq {h : ℝ} (hh : 0 < h) {y : ℝ} {i j : ℤ} (hi : y ∈ Ioc (i * h) ((i + 1) * h))
    (hj : y ∈ Ioc (j * h) ((j + 1) * h)) : i = j := by
  have a1 : (i : ℝ) < j + 1 := lt_of_mul_lt_mul_right (hi.1.trans_le hj.2) hh.le
  have a2 : (j : ℝ) < i + 1 := lt_of_mul_lt_mul_right (hj.1.trans_le hi.2) hh.le
  have b1 : i < j + 1 := by exact_mod_cast a1
  have b2 : j < i + 1 := by exact_mod_cast a2
  omega
private lemma sd_eval (p : Par) (hτ : 0 < p.τ) (hh : 0 < p.h) (S : Finset (ℕ × ℤ)) {q : ℝ × ℝ}
    {k : ℕ}
    {i : ℤ} (hq : q ∈ tcell p k i) (g : ℕ × ℤ → ℝ) :
    ∑ c ∈ S, g c * (tcell p c.1 c.2).indicator (fun _ => 1) q = if (k, i) ∈ S then g (k,
        i) else 0 := by
  rw [← Finset.sum_ite_eq' S (k, i) g]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : q ∈ tcell p c.1 c.2
  · have h1 : ((c.1 : ℤ)) = (k : ℤ) := sd_uniq hτ (by push_cast; exact hc.1)
        (by push_cast; exact hq.1)
    have h2 : c.2 = i := sd_uniq hh hc.2 hq.2
    have h3 : c = (k, i) := Prod.ext (by exact_mod_cast h1) h2
    rw [ite_eq_left h3, indicator_of_mem hc, mul_one]
  · rw [indicator_of_notMem hc, mul_zero, ite_eq_right]
    rintro rfl
    exact hc hq
private lemma sd_wf_cont : Continuous wfNoise := by unfold wfNoise; fun_prop
private lemma sd_sg_cont (κ : ℝ) : Continuous (sg κ) := by
  unfold sg; exact sd_wf_cont.min (by fun_prop)
private lemma sd_wf_mem {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : 0 ≤ wfNoise z ∧ wfNoise z ≤ 1 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  exact Real.sqrt_le_iff.2 ⟨zero_le_one, by nlinarith [hz.1, hz.2]⟩
private lemma sd_pow : ∃ c : ℝ, 0 ≤ c ∧ ∀ a b : ℝ, (a + b) ^ 16 ≤ c * (a ^ 16 + b ^ 16) :=
  ⟨2 ^ (16 - 1), by positivity, fun a b => Even.add_pow_le (by decide)⟩
private lemma sd_ker_sqrt {r : ℝ} (hr : 0 < r) (z : ℝ) : |heatKernel r z| ≤ 1 / Real.sqrt r := by
  rw [abs_of_nonneg (hk_nonneg _ _)]; exact hk_le_one_div_sqrt hr z
private lemma sd_st_uu {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ} {p : Par} {f β : ℝ → ℝ} (hτ : 0 < p.τ)
    (k : ℕ)
    (t : ℝ≥0) (ht : (t : ℝ) = k * p.τ) (y : ℝ) (ω : ℕ → ℝ) :
    uu w p f β t y ω = st w p f β k y ω := by
  have h : ⌊(t : ℝ) / p.τ⌋₊ = k := by rw [ht, mul_div_cancel_right₀ _ hτ.ne', Nat.floor_natCast]
  unfold uu ha
  rw [h, ht, sub_self]; simp
/-- coefficients of the elementary integrand -/
private noncomputable def sda (w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ) (p : Par) (f β : ℝ → ℝ) (t : ℝ≥0)
    (x : ℝ) (k : ℕ) (i : ℤ) (ω : ℕ → ℝ) : ℝ :=
  if k < ⌊(t : ℝ) / p.τ⌋₊ then
    (1 / p.h) * ∫ y in cell p i, heatKernel (t - k * p.τ) (x - y) * sg p.κ (st w p f β k y ω) else 0
private lemma sd_avg {p : Par} (hh : 0 < p.h) (i : ℤ) (g : ℝ → ℝ) {c : ℝ}
    (hg : ∀ y ∈ cell p i, |g y| ≤ c) : |(1 / p.h) * ∫ y in cell p i, g y| ≤ c := by
  have h1 : volume.real (cell p i) = p.h := by
    rw [cell, Real.volume_real_Ioc_of_le (by nlinarith)]; ring
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := g) (C := c)
    (measure_Ioc_lt_top (a := (i * p.h)) (b := ((i + 1) * p.h))) hg
  rw [Real.norm_eq_abs] at h2
  change _ ≤ c * volume.real (cell p i) at h2
  rw [h1] at h2
  rw [abs_mul, abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ hh]
  rw [mul_comm p.h c]; exact h2
private lemma sd_int_meas {Ω : Type*} (m : MeasurableSpace Ω) {g : ℝ × Ω → ℝ} (hg : Measurable g)
    (s : Set ℝ) : Measurable (fun ω => ∫ y in s, g (y, ω)) :=
  (hg.stronglyMeasurable.integral_prod_left' (μ := volume.restrict s)).measurable
private lemma sd_r_ge {τ t : ℝ} (hτ : 0 < τ) {k : ℕ} (ht : 0 ≤ t) (hk : k < ⌊t / τ⌋₊) :
    (k + 1) * τ ≤ t := by
  have h1 : ((k + 1 : ℕ) : ℝ) ≤ t / τ := (Nat.le_floor_iff (by positivity)).1 hk
  rw [le_div_iff₀ hτ] at h1; push_cast at h1; exact h1
section
variable {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ} {f β : ℝ → ℝ} {Lp Cb : ℝ}
private lemma sd_a_bdd (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hβ : Continuous β)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) (h0 : 0 ≤ β 0)
    (h1 : β 1 ≤ 0) {p : Par} (hp : p.Ok Lp) (t : ℝ≥0) (x : ℝ) (k : ℕ) (i : ℤ) (ω : ℕ → ℝ) :
    |sda w p f β t x k i ω| ≤ 1 / Real.sqrt p.τ := by
  unfold sda
  split_ifs with hk
  · refine sd_avg hp.h_pos i _ fun y _ => ?_
    have hm := st_mem (w := w) hf hfm hβ hL h0 h1 hp k y ω
    have hr := sd_r_ge hp.τ_pos t.2 hk
    have hr' : p.τ ≤ t - k * p.τ := by change _ ≤ (t : ℝ) at hr; linarith
    rw [abs_mul, abs_of_nonneg (sg_nonneg hp.κ_nonneg hm)]
    have := (sg_le (κ := p.κ) hm).2
    calc _ ≤ 1 / Real.sqrt (t - k * p.τ) * 1 := mul_le_mul (sd_ker_sqrt (hp.τ_pos.trans_le hr') _)
          (by linarith) (sg_nonneg hp.κ_nonneg hm) (by positivity)
      _ ≤ _ := by
        rw [mul_one]
        exact one_div_le_one_div_of_le (Real.sqrt_pos.2 hp.τ_pos) (Real.sqrt_le_sqrt hr')
  · rw [abs_zero]; positivity
private lemma sd_a_meas {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → ℝ))} (hw : IsWN w)
    (hF : IsWhiteNoise F gI w) (hf : Continuous f) (hβ : Continuous β) {p : Par} (hp : p.Ok Lp)
    (t : ℝ≥0) (x : ℝ) (k : ℕ) (i : ℤ) (s : ℝ≥0) (hs : (s : ℝ) = k * p.τ) :
    Measurable[F s] (sda w p f β t x k i) := by
  unfold sda
  split_ifs with hk
  · have h := st_adapted hw hF hf hβ hp k s hs.ge
    refine (sd_int_meas (F s) (g := fun q => heatKernel (t - k * p.τ) (x - q.1) *
      sg p.κ (st w p f β k q.1 q.2)) ?_ (cell p i)).const_mul _
    let _ : MeasurableSpace (ℕ → ℝ) := F s
    exact ((hk_cont _).measurable.comp (measurable_const.sub measurable_fst)).mul
      ((sd_sg_cont _).measurable.comp h)
  · exact measurable_const
private lemma sd_powint {X : (ℕ → ℝ) → ℝ} (hX : Measurable X) (M : ℝ) (hM : ∀ ω, |X ω| ≤ M)
    (m : ℕ) :
    Integrable (fun ω => X ω ^ m) gI := by
  refine Integrable.of_bound (hX.pow_const m).aestronglyMeasurable (M ^ m) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hM ω) m
private lemma sd_uu_m (hw : IsWN w) (hf : Continuous f) (hβ : Continuous β) {p : Par} (hp : p.Ok Lp)
    (t : ℝ≥0) (x : ℝ) : Measurable (uu w p f β t x) := by
  have h := uu_meas (w := w) (f := f) (β := β) hw hf hβ hp
  generalize uu w p f β = v at h ⊢
  exact h.comp (measurable_prodMk_left (x := (t, x)))
private lemma sd_key (hw : IsWN w) (C : ℝ → ℝ) (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hβ : Continuous β)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) (h0 : 0 ≤ β 0)
    (h1 : β 1 ≤ 0)
    (hmod : ∀ (n : ℕ) (T : ℝ) (t t' : ℝ≥0) (x x' : ℝ), (t : ℝ) ≤ T → (t' : ℝ) ≤ T →
        ∫ ω, ((uu w (par Lp n) f β t x ω - ha t f x) - (uu w (par Lp n) f β t' x' ω -
            ha t' f x')) ^ 16
          ∂gI ≤ C T * (Real.sqrt |(t : ℝ) - t'| + |x - x'| + Real.sqrt (par Lp n).τ) ^ 8)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (s : ℝ≥0) (y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (s' : ℝ≥0) (y' : ℝ), |(s' : ℝ) - s| ≤ (par Lp n).τ → |y' - y| ≤ (par Lp n).h →
      ∫⁻ ω, ENNReal.ofReal |φ (uu w (par Lp n) f β s' y' ω) - φ (uu w (par Lp n) f β s y ω)| ∂gI ≤
        ENNReal.ofReal ε := by
  obtain ⟨K, hK, hKφ⟩ := sd_modc hφ (half_pos hε)
  obtain ⟨c, hc0, hcp⟩ := sd_pow
  have hq : Tendsto (fun n => K * c * (|C (s + 1)| * (Real.sqrt (par Lp n).τ + (par Lp n).h +
      Real.sqrt (par Lp n).τ) ^ 8)) atTop (𝓝 0) := by
    have a1 : Tendsto (fun n => Real.sqrt (par Lp n).τ) atTop (𝓝 0) := by
      simpa using (sd_tau_lim Lp).sqrt
    have a2 := (((a1.add (sd_h_lim Lp)).add a1).pow 8).const_mul (|C (s + 1)|)
    simpa using a2.const_mul (K * c)
  have hc : ContinuousWithinAt (fun q : ℝ × ℝ => K * c * (ha q.1 f q.2 - ha s f y) ^ 16)
      (Ici 0 ×ˢ univ) ((s : ℝ), y) :=
    (((ha_cont hf hfm _ (show ((s : ℝ), y) ∈ Ici (0 : ℝ) ×ˢ univ from ⟨s.2,
        trivial⟩)).sub continuousWithinAt_const).pow 16).const_mul _
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.1 hc (ε / 4) (by positivity)
  have ev1 : ∀ᶠ n in atTop, K * c * (|C (s + 1)| * (Real.sqrt (par Lp n).τ + (par Lp n).h +
      Real.sqrt (par Lp n).τ) ^ 8) ≤ ε / 4 := hq.eventually_le_const (by positivity)
  have ev2 : ∀ᶠ n in atTop, (par Lp n).τ < δ := (sd_tau_lim Lp).eventually_lt_const hδ
  have ev3 : ∀ᶠ n in atTop, (par Lp n).h < δ := (sd_h_lim Lp).eventually_lt_const hδ
  refine (ev1.and (ev2.and ev3)).mono fun n hn' s' y' hs' hy' => ?_
  obtain ⟨hn, hn1, hn2⟩ := hn'
  have hp := par_ok Lp n
  have hmn := hmod n
  clear hmod hq ev1 ev2 ev3
  generalize par Lp n = p at hp hmn hn hn1 hn2 hs' hy' ⊢
  have hum : ∀ t x, Measurable (uu w p f β t x) := sd_uu_m hw hf hβ hp
  have hd1 := hd (x := ((s' : ℝ), y')) ⟨s'.2, trivial⟩ (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (hs'.trans_lt hn1) (hy'.trans_lt hn2))
  set d := ha s' f y' - ha s f y with hdd
  have hd2 : K * c * d ^ 16 ≤ ε / 4 := by
    rw [Real.dist_eq] at hd1
    have := (le_abs_self _).trans hd1.le
    simpa using this
  set X : (ℕ → ℝ) → ℝ := fun ω => (uu w p f β s' y' ω - ha s' f y') -
    (uu w p f β s y ω - ha s f y) with hX
  have hXm : Measurable X := ((hum _ _).sub_const _).sub ((hum _ _).sub_const _)
  have hXi : Integrable (fun ω => X ω ^ 16) gI := by
    refine sd_powint hXm 2 (fun ω => ?_) 16
    have a1 := uu_mem (w := w) hf hfm hβ hL h0 h1 hp s' y' ω
    have a2 := uu_mem (w := w) hf hfm hβ hL h0 h1 hp s y ω
    have a3 := ha_mem s'.2 hf.measurable hfm y'
    have a4 := ha_mem s.2 hf.measurable hfm y
    change ha (s' : ℝ) f y' ∈ _ at a3
    change ha (s : ℝ) f y ∈ _ at a4
    rw [hX, abs_le]; constructor <;> simp only [] <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2,
        a4.1, a4.2]
  have hXb : K * c * ∫ ω, X ω ^ 16 ∂gI ≤ ε / 4 := by
    have hτ1 := hp.τ_le
    have hT1 : (s' : ℝ) ≤ (s : ℝ) + 1 :=
        (sub_le_iff_le_add'.1 ((le_abs_self _).trans (hs'.trans hτ1)))
    have hT2 : (s : ℝ) ≤ (s : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    have hm := hmn ((s : ℝ) + 1) s' s y' y hT1 hT2
    have hm2 : (Real.sqrt |(s' : ℝ) - s| + |y' - y| + Real.sqrt p.τ) ^ 8 ≤
        (Real.sqrt p.τ + p.h + Real.sqrt p.τ) ^ 8 :=
      pow_le_pow_left₀ (by positivity)
          (add_le_add (add_le_add (Real.sqrt_le_sqrt hs') hy') le_rfl) 8
    have hm3 := hm.trans (mul_le_mul (le_abs_self _) hm2 (by positivity) (abs_nonneg _))
    exact (mul_le_mul_of_nonneg_left hm3 (by positivity)).trans hn
  have hXe : ∀ ω, uu w p f β s' y' ω - uu w p f β s y ω = X ω + d := fun ω => by
    simp only [hX, hdd]; ring
  clear_value X d
  have hpt : ∀ ω, |φ (uu w p f β s' y' ω) - φ (uu w p f β s y ω)| ≤
      ε / 2 + (K * c * X ω ^ 16 + K * c * d ^ 16) := fun ω => by
    have a1 := hKφ _ (uu_mem (w := w) hf hfm hβ hL h0 h1 hp s' y' ω) _
      (uu_mem (w := w) hf hfm hβ hL h0 h1 hp s y ω)
    rw [hXe ω] at a1
    have a2 := mul_le_mul_of_nonneg_left (hcp (X ω) d) hK
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · refine ENNReal.ofReal_le_ofReal ?_
    have i1 := hXi.const_mul (K * c)
    have i2 : Integrable (fun _ : ℕ → ℝ => K * c * d ^ 16) gI := integrable_const _
    have i3 : Integrable (fun ω => K * c * X ω ^ 16 + K * c * d ^ 16) gI := i1.add i2
    have i0 : Integrable (fun _ : ℕ → ℝ => ε / 2) gI := integrable_const _
    calc _ ≤ ∫ ω, (ε / 2 + (K * c * X ω ^ 16 + K * c * d ^ 16)) ∂gI :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (i0.add i3) (ae_of_all _ hpt)
      _ = ε / 2 + (K * c * (∫ ω, X ω ^ 16 ∂gI) + K * c * d ^ 16) := by
          rw [integral_add i0 i3, integral_add i1 i2, integral_const_mul]; simp
      _ ≤ ε := by linarith
  · obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s :=
        Icc (0 : ℝ) 1) hφ.continuousOn
    have j1 : Measurable fun ω => φ (uu w p f β s' y' ω) := hφ.measurable.comp (hum s' y')
    have j2 : Measurable fun ω => φ (uu w p f β s y ω) := hφ.measurable.comp (hum s y)
    have j3 := (j1.sub j2).norm.aestronglyMeasurable (μ := gI)
    refine Integrable.of_bound j3 (B + B) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hB _ (uu_mem (w := w) hf hfm hβ hL h0 h1 hp s' y' ω))
      (hB _ (uu_mem (w := w) hf hfm hβ hL h0 h1 hp s y ω)))
  · exact ae_of_all _ fun _ => abs_nonneg _
/-- drift error -/
private noncomputable def sdD (w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ) (p : Par) (f β : ℝ → ℝ) (t : ℝ≥0)
    (x : ℝ) (ω : ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.range ⌊(t : ℝ) / p.τ⌋₊, p.τ * ∫ y, heatKernel (t - k * p.τ) (x - y) *
    β (st w p f β k y ω)) - dr β (uu w p f β) t x ω
/-- clipping error -/
private noncomputable def sdR (w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ) (p : Par) (f β : ℝ → ℝ) (t : ℝ≥0)
    (x : ℝ) (ω : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range ⌊(t : ℝ) / p.τ⌋₊, ∑ i ∈ box p, sda w p f β t x k i ω *
    (w (tcell p k i) ω - clip p.lev (w (tcell p k i) ω))
private lemma sd_drift_meas (hw : IsWN w) (hf : Continuous f) (hβ : Continuous β) {p : Par}
    (hp : p.Ok Lp) (t : ℝ≥0) (x : ℝ) : Measurable (sdD w p f β t x) := by
  have h1 : Measurable fun q : (ℝ × ℝ) × (ℕ → ℝ) => heatKernel ((t : ℝ) - q.1.1) (x - q.1.2) *
      β (uu w p f β q.1.1.toNNReal q.1.2 q.2) := by
    refine (hk_meas.comp ((measurable_const.sub measurable_fst.fst).prodMk
      (measurable_const.sub measurable_fst.snd))).mul (hβ.measurable.comp ?_)
    have h := uu_meas (w := w) (f := f) (β := β) hw hf hβ hp
    generalize uu w p f β = v at h ⊢
    exact h.comp
      ((measurable_fst.fst.real_toNNReal.prodMk measurable_fst.snd).prodMk measurable_snd)
  have h2 : ∀ k : ℕ, Measurable fun q : ℝ × (ℕ → ℝ) => heatKernel ((t : ℝ) - k * p.τ) (x - q.1) *
      β (st w p f β k q.1 q.2) := fun k =>
    ((hk_cont _).measurable.comp (measurable_const.sub measurable_fst)).mul
      (hβ.measurable.comp (st_meas hw hf hβ hp k))
  unfold sdD dr
  have g1 : Measurable fun ω => ∑ k ∈ Finset.range ⌊(t : ℝ) / p.τ⌋₊, p.τ * ∫ y,
      heatKernel (t - k * p.τ) (x - y) * β (st w p f β k y ω) := by
    refine Finset.measurable_sum _ fun k _ => ?_
    have := sd_int_meas _ (h2 k) univ
    simp only [Measure.restrict_univ] at this
    exact this.const_mul _
  have g2 := (h1.stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (Ioc (0 : ℝ) t ×ˢ univ))).measurable
  exact g1.sub g2
private lemma sd_ker_int (t : ℝ≥0) (x c : ℝ) :
    IntegrableOn (fun q : ℝ × ℝ => heatKernel ((t : ℝ) - q.1) (x - q.2) * c)
        (Ioc (0 : ℝ) t ×ˢ univ) := by
  have hm : Measurable fun q : ℝ × ℝ => heatKernel ((t : ℝ) - q.1) (x - q.2) :=
    hk_meas.comp ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub
        measurable_snd))
  refine Integrable.mul_const ?_ c
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun s => hk_integrable (t -
      s) x, ?_⟩
  refine Integrable.of_bound hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable 1
    (ae_of_all _ fun s => ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (hk_nonneg _ _)]
  rw [abs_of_nonneg (integral_nonneg fun _ => hk_nonneg _ _)]
  rcases lt_or_ge 0 ((t : ℝ) - s) with h | h
  · exact (hk_integral h x).le
  · have : ∀ y, heatKernel ((t : ℝ) - s) y = 0 := fun y => by
      unfold heatKernel
      rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith [Real.pi_pos])]; simp
    simp [this]
private lemma sd_drift_bdd (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hβ : Continuous β)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) (h0 : 0 ≤ β 0)
    (h1 : β 1 ≤ 0) (hb : ∀ z ∈ Icc (0 : ℝ) 1, |β z| ≤ Cb) (t : ℝ≥0) (x : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ p : Par, p.Ok Lp → ∀ ω, |sdD w p f β t x ω| ≤ M := by
  have hC : 0 ≤ Cb := (abs_nonneg _).trans (hb 0 (by simp))
  set D := ∫ q in Ioc (0 : ℝ) t ×ˢ univ, heatKernel ((t : ℝ) - q.1) (x - q.2) * Cb with hD
  have hD0 : 0 ≤ D := integral_nonneg fun _ => mul_nonneg (hk_nonneg _ _) hC
  refine ⟨t * Cb + D, add_nonneg (mul_nonneg t.coe_nonneg hC) hD0, fun p hp ω => ?_⟩
  have e1 : |dr β (uu w p f β) t x ω| ≤ D := by
    rw [← Real.norm_eq_abs, dr]
    refine norm_integral_le_of_norm_le (sd_ker_int t x Cb) (ae_of_all _ fun q => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hk_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hb _ (uu_mem hf hfm hβ hL h0 h1 hp _ _ _)) (hk_nonneg _ _)
  have e2 : ∀ k ∈ Finset.range ⌊(t : ℝ) / p.τ⌋₊, |p.τ * ∫ y, heatKernel (t - k * p.τ) (x - y) *
      β (st w p f β k y ω)| ≤ p.τ * Cb := fun k hk => by
    have hr := sd_r_ge hp.τ_pos t.coe_nonneg (Finset.mem_range.1 hk)
    have hr' : 0 < t - k * p.τ := by linarith [hp.τ_pos]
    have h3 : ‖∫ y, heatKernel (t - k * p.τ) (x - y) * β (st w p f β k y ω)‖ ≤
        ∫ y, heatKernel (t - k * p.τ) (x - y) * Cb := by
      refine norm_integral_le_of_norm_le ((hk_integrable (t - k * p.τ) x).mul_const Cb)
        (ae_of_all _ fun y => ?_)
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hk_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (hb _ (st_mem hf hfm hβ hL h0 h1 hp _ _ _)) (hk_nonneg _ _)
    rw [integral_mul_const, hk_integral hr', one_mul] at h3
    rw [abs_mul, abs_of_pos hp.τ_pos]
    exact mul_le_mul_of_nonneg_left h3 hp.τ_pos.le
  refine (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum e2).trans ?_)) e1)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hC
  exact (le_div_iff₀ hp.τ_pos).1 (Nat.floor_le (div_nonneg t.coe_nonneg hp.τ_pos.le))
private lemma sd_clip_int (hw : IsWN w) (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hβ : Continuous β)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) (h0 : 0 ≤ β 0)
    (h1 : β 1 ≤ 0) {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → ℝ))}
    (hF : IsWhiteNoise F gI w) {p : Par} (hp : p.Ok Lp) (t : ℝ≥0) (x : ℝ) :
    Integrable (fun ω => sdR w p f β t x ω ^ 2) gI := by
  refine MemLp.integrable_sq (memLp_finsetSum _ fun k _ => memLp_finsetSum _ fun i _ => ?_)
  have hA : IsAdmissible (tcell p k i) := by
    refine ⟨measurableSet_Ioc.prod measurableSet_Ioc, ?_⟩
    rw [tcell, cell, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  have h2 := hw.memLp _ hA
  have hc : MemLp (fun ω => clip p.lev (w (tcell p k i) ω)) 2 gI := by
    refine MemLp.of_bound (C := p.lev) ?_ (ae_of_all _ fun ω => ?_)
    · have := hw.meas _ hA
      unfold clip; exact (measurable_const.max (measurable_const.min this)).aestronglyMeasurable
    · have := hp.lev_nonneg
      rw [Real.norm_eq_abs, clip, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have ha : Measurable (sda w p f β t x k i) :=
    (sd_a_meas hw hF hf hβ hp t x k i ⟨k * p.τ, mul_nonneg k.cast_nonneg hp.τ_pos.le⟩ rfl).mono
      (F.le _) le_rfl
  refine (h2.sub hc).of_le_mul (c := 1 / Real.sqrt p.τ)
    (ha.aestronglyMeasurable.mul (h2.sub hc).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (sd_a_bdd hf hfm hβ hL h0 h1 hp t x k i ω) (norm_nonneg _)
private lemma sd_clip_sq {l : ℝ} (hl : 0 < l) (z : ℝ) : (z - clip l z) ^ 2 ≤ z ^ 8 / l ^ 6 := by
  have h8 : 0 ≤ z ^ 8 := Even.pow_nonneg (by decide) _
  rcases le_or_gt |z| l with h | h
  · have : clip l z = z := by
      rw [clip, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]
    rw [this, sub_self, zero_pow two_ne_zero]; positivity
  · have h1 : (z - clip l z) ^ 2 ≤ z ^ 2 := by
      rw [sq_le_sq, clip]
      rcases le_total 0 z with hz | hz
      · rw [abs_of_nonneg hz] at h
        rw [min_eq_left h.le, max_eq_right (by linarith), abs_of_nonneg hz,
            abs_of_nonneg] <;> linarith
      · rw [abs_of_nonpos hz] at h
        rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos hz, abs_of_nonpos]
          <;> linarith
    refine h1.trans ?_
    rw [le_div_iff₀ (by positivity), show z ^ 8 = z ^ 2 * z ^ 6 by ring]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← Even.pow_abs (by decide : Even 6) z]
    exact pow_le_pow_left₀ hl.le h.le 6
private lemma sd_gau {l v : ℝ} (hl : 0 < l) (hv : 0 ≤ v) :
    ∫ z, (z - clip l z) ^ 2 ∂(gaussianReal 0 v.toNNReal) ≤
      v ^ 4 * (∫ z, z ^ 8 ∂(gaussianReal 0 1)) / l ^ 6 := by
  have hm : gaussianReal 0 v.toNNReal = (gaussianReal 0 1).map (Real.sqrt v * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext; simp [Real.sq_sqrt hv, hv]
  have hi : Integrable (fun z : ℝ => z ^ 8) (gaussianReal 0 v.toNNReal) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := v.toNNReal) 8).integrable_norm_pow (by norm_num)
    refine this.congr (ae_of_all _ fun z => ?_)
    simp [Even.pow_abs (by decide : Even 8)]
  calc _ ≤ ∫ z, z ^ 8 / l ^ 6 ∂(gaussianReal 0 v.toNNReal) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hi.div_const _)
          (ae_of_all _ (sd_clip_sq hl))
    _ = _ := by
      rw [integral_div, hm, integral_map (by fun_prop) (by fun_prop)]
      simp_rw [mul_pow]
      rw [integral_const_mul, show Real.sqrt v ^ 8 = (Real.sqrt v ^ 2) ^ 4 by ring, Real.sq_sqrt hv]
private lemma sd_clip (hw : IsWN w) (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hβ : Continuous β)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) (h0 : 0 ≤ β 0)
    (h1 : β 1 ≤ 0) (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → ℝ)))
    (hF : IsWhiteNoise F gI w)
    (horth : ∀ (p : Par) (Lp : ℝ), p.Ok Lp → ∀ (K : ℕ) (a : ℕ → ℤ → (ℕ → ℝ) → ℝ),
        (∀ (k : ℕ) (i : ℤ) (t : ℝ≥0), (t : ℝ) = (k : ℝ) * p.τ → Measurable[F t] (a k i)) →
        (∃ A, ∀ k i ω, |a k i ω| ≤ A) →
        ∫ ω, (∑ k ∈ Finset.range K, ∑ i ∈ box p, a k i ω *
            (w (tcell p k i) ω - clip p.lev (w (tcell p k i) ω))) ^ 2 ∂gI =
          (∑ k ∈ Finset.range K, ∑ i ∈ box p, ∫ ω, a k i ω ^ 2 ∂gI) *
            ∫ z, (z - clip p.lev z) ^ 2 ∂(gaussianReal 0 (Real.toNNReal (p.τ * p.h))))
    (t : ℝ≥0) (x : ℝ) :
    Tendsto (fun n => ∫ ω, sdR w (par Lp n) f β t x ω ^ 2 ∂gI) atTop (𝓝 0) := by
  set m := ∫ z, z ^ 8 ∂(gaussianReal 0 1) with hmd
  have hm0 : 0 ≤ m := integral_nonneg fun z => Even.pow_nonneg (by decide) _
  have hlim : Tendsto (fun n : ℕ => 128 * t * m * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (128 * t * m)
  refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hlim
  have hp := par_ok Lp n
  have e := horth (par Lp n) Lp hp ⌊(t : ℝ) / (par Lp n).τ⌋₊ (sda w (par Lp n) f β t x)
    (sd_a_meas hw hF hf hβ hp t x) ⟨_, sd_a_bdd hf hfm hβ hL h0 h1 hp t x⟩
  have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
  have hl : 0 < (par Lp n).lev := by simp only [par]; positivity
  have h2 := sd_gau hl (mul_pos hp.τ_pos hp.h_pos).le
  have h3 : ∑ k ∈ Finset.range ⌊(t : ℝ) / (par Lp n).τ⌋₊, ∑ i ∈ box (par Lp n),
      ∫ ω, sda w (par Lp n) f β t x k i ω ^ 2 ∂gI ≤
      (t / (par Lp n).τ) * (2 * ((n : ℝ) + 1) ^ 2 * (1 / (par Lp n).τ)) := by
    have a1 : ∀ k i, ∫ ω, sda w (par Lp n) f β t x k i ω ^ 2 ∂gI ≤ 1 / (par Lp n).τ := fun k i => by
      have : ∫ _ : ℕ → ℝ, 1 / (par Lp n).τ ∂gI = 1 / (par Lp n).τ := by simp
      rw [← this]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
        (ae_of_all _ fun ω => ?_)
      have h := pow_le_pow_left₀ (abs_nonneg _) (sd_a_bdd (w :=
          w) hf hfm hβ hL h0 h1 hp t x k i ω) 2
      rwa [sq_abs, div_pow, one_pow, Real.sq_sqrt hp.τ_pos.le] at h
    have a2 : ((box (par Lp n)).card : ℝ) = 2 * ((n : ℝ) + 1) ^ 2 := by
      have : (box (par Lp n)).card = 2 * (n + 1) ^ 2 := by
        rw [box, Int.card_Ico]; simp only [par]; omega
      rw [this]; push_cast; ring
    have hτ := hp.τ_pos
    calc _ ≤ ∑ k ∈ Finset.range ⌊(t : ℝ) / (par Lp n).τ⌋₊, ∑ i ∈ box (par Lp n), 1 / (par Lp n).τ :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => a1 k i
      _ = (⌊(t : ℝ) / (par Lp n).τ⌋₊ : ℝ) * (2 * ((n : ℝ) + 1) ^ 2 * (1 / (par Lp n).τ)) := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, a2]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg t.2 hτ.le)) (by positivity)
  unfold sdR
  rw [e]
  refine (mul_le_mul h3 h2 (integral_nonneg fun _ => sq_nonneg _) (by
    have := hp.τ_pos; have := t.2; positivity)).trans ?_
  have hτN : (par Lp n).τ * ((n : ℝ) + 1) ^ 6 ≤ 1 := by
    simp only [par]
    rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, div_mul_eq_mul_div,
      inv_mul_cancel₀ (by positivity)]
    exact (div_le_one (by positivity)).2 (by linarith [abs_nonneg Lp])
  have hh : (par Lp n).h = 1 / ((n : ℝ) + 1) := rfl
  have hle : (par Lp n).lev = 1 / (2 * ((n : ℝ) + 1) ^ 2) := rfl
  have hτ := hp.τ_pos
  rw [hh, hle]
  generalize (par Lp n).τ = τ at hτN hτ ⊢
  generalize (n : ℝ) + 1 = N at hN hτN ⊢
  have hN0 : 0 < N := by linarith
  have ht0 : (0 : ℝ) ≤ t := t.2
  have e1 : t / τ * (2 * N ^ 2 * (1 / τ)) * ((τ * (1 / N)) ^ 4 * m / (1 / (2 * N ^ 2)) ^ 6) =
      128 * t * m * ((τ * N ^ 6) ^ 2 * (1 / N) ^ 2) := by field_simp; ring
  rw [e1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have b1 : (τ * N ^ 6) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hτN
  have b2 : 1 / N ≤ 1 := (div_le_one hN0).2 hN
  have b3 : 0 < 1 / N := by positivity
  nlinarith
private noncomputable def sdS (w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ) (p : Par) (f β : ℝ → ℝ) (t : ℝ≥0)
    (x : ℝ) (q : ℝ × ℝ) (ω : ℕ → ℝ) : ℝ :=
  (∑ c ∈ Finset.range ⌊(t : ℝ) / p.τ⌋₊ ×ˢ box p, sda w p f β t x c.1 c.2 ω *
    (tcell p c.1 c.2).indicator (fun _ => 1) q) - noiseIntegrand (uu w p f β) t x q ω
private lemma sd_S_meas (hw : IsWN w) (hf : Continuous f) (hβ : Continuous β) {p : Par}
    (hp : p.Ok Lp) (t : ℝ≥0) (x : ℝ) :
    Measurable fun q : (ℝ × ℝ) × (ℕ → ℝ) => sdS w p f β t x q.1 q.2 := by
  have h1 : ∀ k i, Measurable (sda w p f β t x k i) := fun k i => by
    unfold sda
    split_ifs
    · exact (sd_int_meas _ (g := fun q => heatKernel (t - k * p.τ) (x - q.1) *
        sg p.κ (st w p f β k q.1 q.2)) (((hk_cont _).measurable.comp
          (measurable_const.sub measurable_fst)).mul ((sd_sg_cont _).measurable.comp
            (st_meas hw hf hβ hp k))) (cell p i)).const_mul _
    · exact measurable_const
  have h2 : Measurable fun q : (ℝ × ℝ) × (ℕ → ℝ) => ∑ c ∈ Finset.range ⌊(t : ℝ) / p.τ⌋₊ ×ˢ box p,
      sda w p f β t x c.1 c.2 q.2 * (tcell p c.1 c.2).indicator (fun _ => (1 : ℝ)) q.1 := by
    refine Finset.measurable_sum _ fun c _ => ((h1 _ _).comp measurable_snd).mul ?_
    exact (measurable_const.indicator (measurableSet_Ioc.prod measurableSet_Ioc)).comp
        measurable_fst
  have h3 : Measurable fun q : (ℝ × ℝ) × (ℕ → ℝ) => noiseIntegrand (uu w p f β) t x q.1 q.2 := by
    have h := uu_meas (w := w) (f := f) (β := β) hw hf hβ hp
    generalize uu w p f β = v at h ⊢
    have a1 : Measurable fun q : (ℝ × ℝ) × (ℕ → ℝ) => v q.1.1.toNNReal q.1.2 q.2 := h.comp
      ((measurable_fst.fst.real_toNNReal.prodMk measurable_fst.snd).prodMk measurable_snd)
    have a2 : Measurable fun q : (ℝ × ℝ) × (ℕ → ℝ) => heatKernel ((t : ℝ) - q.1.1) (x - q.1.2) :=
      hk_meas.comp ((measurable_const.sub measurable_fst.fst).prodMk
        (measurable_const.sub measurable_fst.snd))
    have a3 : Measurable fun q : (ℝ × ℝ) × (ℕ → ℝ) =>
        (Ioc (0 : ℝ) t).indicator (fun _ => (1 : ℝ)) q.1.1 :=
      (measurable_const.indicator measurableSet_Ioc).comp measurable_fst.fst
    exact a3.mul (a2.mul (sd_wf_cont.measurable.comp a1))
  exact h2.sub h3
private lemma sd_S_zero {p : Par} (hp : p.Ok Lp) (t : ℝ≥0) (x : ℝ) (q : ℝ × ℝ) (ω : ℕ → ℝ)
    (hq : q.1 ∉ Ioc (0 : ℝ) t) : sdS w p f β t x q ω = 0 := by
  rw [sdS, noiseIntegrand, indicator_of_notMem hq, zero_mul, sub_zero]
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [indicator_of_notMem, mul_zero]
  intro hc2
  have hk := Finset.mem_range.1 (Finset.mem_product.1 hc).1
  have := sd_r_ge hp.τ_pos t.2 hk
  exact hq ⟨(mul_nonneg c.1.cast_nonneg hp.τ_pos.le).trans_lt hc2.1.1, hc2.1.2.trans this⟩
/-- fibre bound of the squared error, uniform in the mesh -/
private lemma sd_S_fib (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hβ : Continuous β)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) (h0 : 0 ≤ β 0)
    (h1 : β 1 ≤ 0) {p : Par} (hp : p.Ok Lp) (t : ℝ≥0) (x : ℝ) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) :
    ∫⁻ y, ∫⁻ ω, ENNReal.ofReal (sdS w p f β t x (s, y) ω ^ 2) ∂gI ≤
      ENNReal.ofReal (8 / Real.sqrt (t - s)) := by
  have ha : 0 < t - s := by linarith [hs.2]
  have hh := hp.h_pos
  obtain ⟨k, hk⟩ := sd_exk hp.τ_pos hs.1
  set c := 1 / Real.sqrt (t - s) with hc
  have hc0 : 0 ≤ c := by positivity
  have hr : 0 < t - k * p.τ := by linarith [hk.1]
  have hrc : 1 / Real.sqrt (t - k * p.τ) ≤ c :=
    one_div_le_one_div_of_le (Real.sqrt_pos.2 ha) (Real.sqrt_le_sqrt (by linarith [hk.1]))
  set I : ℝ × ℝ → ℝ≥0∞ := {q : ℝ × ℝ | q.1 ∈ Icc (q.2 - p.h) (q.2 + p.h)}.indicator
    (fun q => ENNReal.ofReal (heatKernel (t - k * p.τ) (x - q.2))) with hI
  have hIs : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Icc (q.2 - p.h) (q.2 + p.h)} :=
    (measurableSet_le (measurable_snd.sub_const _) measurable_fst).inter
      (measurableSet_le measurable_fst (measurable_snd.add_const _))
  have hIm : Measurable I := (((hk_cont _).measurable.comp
    (measurable_const.sub measurable_snd)).ennreal_ofReal).indicator hIs
  have hII : ∫⁻ y, ∫⁻ y', I (y, y') = ENNReal.ofReal (2 * p.h) := by
    rw [lintegral_lintegral_swap (f := fun y y' => I (y, y')) hIm.aemeasurable]
    have : ∀ y', ∫⁻ y, I (y, y') = ENNReal.ofReal (heatKernel (t - k * p.τ) (x - y')) *
        ENNReal.ofReal (2 * p.h) := fun y' => by
      have e : (fun y => I (y, y')) = (Icc (y' - p.h) (y' + p.h)).indicator
          (fun _ => ENNReal.ofReal (heatKernel (t - k * p.τ) (x - y'))) := by
        ext y; simp only [hI, indicator, mem_ofPred_eq]
      rw [e, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
      congr 2; ring
    simp_rw [this]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal
      (hk_integrable _ _) (ae_of_all _ fun _ => hk_nonneg _ _), hk_integral hr]
    simp
  have hpt : ∀ y ω, ENNReal.ofReal (sdS w p f β t x (s, y) ω ^ 2) ≤
      ENNReal.ofReal (c / p.h) * (∫⁻ y', I (y, y')) + ENNReal.ofReal (c * heatKernel (t - s) (x -
          y)) :=
    fun y ω => by
    obtain ⟨i, hi⟩ := sd_exi hh y
    have hq : (s, y) ∈ tcell p k i := ⟨hk, hi⟩
    have hu := sd_wf_mem (uu_mem (w := w) hf hfm hβ hL h0 h1 hp s.toNNReal y ω)
    have hsm := fun y' => st_mem (w := w) hf hfm hβ hL h0 h1 hp k y' ω
    have hpi : IntegrableOn (fun y' => heatKernel (t - k * p.τ) (x - y')) (cell p i) :=
      (hk_integrable _ _).integrableOn
    set J := ∫ y' in cell p i, heatKernel (t - k * p.τ) (x - y') with hJ
    have hJ0 : 0 ≤ J := integral_nonneg fun _ => hk_nonneg _ _
    have hA : ∃ A, 0 ≤ A ∧ A ≤ c ∧ A ≤ 1 / p.h * J ∧
        sdS w p f β t x (s, y) ω = A - noiseIntegrand (uu w p f β) t x (s, y) ω := by
      by_cases hkS : (k, i) ∈ Finset.range ⌊(t : ℝ) / p.τ⌋₊ ×ˢ box p
      · have hkK := Finset.mem_range.1 (Finset.mem_product.1 hkS).1
        refine ⟨sda w p f β t x k i ω, ?_, ?_, ?_, by
          rw [sdS, sd_eval p hp.τ_pos hh _ hq fun c => sda w p f β t x c.1 c.2 ω, ite_eq_left hkS]⟩
        all_goals rw [sda, ite_eq_left hkK]
        · exact mul_nonneg (by positivity) (integral_nonneg fun y' =>
            mul_nonneg (hk_nonneg _ _) (sg_nonneg hp.κ_nonneg (hsm y')))
        · refine (le_abs_self _).trans (sd_avg hh i _ fun y' _ => ?_)
          rw [abs_mul, abs_of_nonneg (sg_nonneg hp.κ_nonneg (hsm y'))]
          exact (mul_le_of_le_one_right (abs_nonneg _)
            (by linarith [(sg_le (κ := p.κ) (hsm y')).2])).trans ((sd_ker_sqrt hr _).trans hrc)
        · refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (ae_of_all _ fun y' =>
            mul_nonneg (hk_nonneg _ _) (sg_nonneg hp.κ_nonneg (hsm y'))) hpi (ae_of_all _ fun y' =>
              mul_le_of_le_one_right (hk_nonneg _ _) (by linarith [(sg_le (κ := p.κ) (hsm y')).2])))
              (by positivity)
      · refine ⟨0, le_rfl, hc0, by positivity, by
          rw [sdS, sd_eval p hp.τ_pos hh _ hq fun c => sda w p f β t x c.1 c.2 ω, ite_eq_right hkS]⟩
    obtain ⟨A, hA0, hA1, hA2, hA3⟩ := hA
    have hH : ∃ H, 0 ≤ H ∧ H ≤ c ∧ H ≤ heatKernel (t - s) (x - y) ∧
        noiseIntegrand (uu w p f β) t x (s, y) ω = H := by
      refine ⟨_, ?_, ?_, ?_, by
        rw [noiseIntegrand, indicator_of_mem (⟨hs.1, hs.2.le⟩ : s ∈ Ioc (0 : ℝ) t), one_mul]⟩
      · exact mul_nonneg (hk_nonneg _ _) hu.1
      · exact (mul_le_of_le_one_right (hk_nonneg _ _) hu.2).trans (hk_le_one_div_sqrt ha _)
      · exact mul_le_of_le_one_right (hk_nonneg _ _) hu.2
    obtain ⟨H, hH0, hH1, hH2, hH3⟩ := hH
    have hfinal : sdS w p f β t x (s, y) ω ^ 2 ≤ c / p.h * J + c * heatKernel (t - s) (x - y) := by
      rw [hA3, hH3]
      have e1 := mul_le_mul hA1 hA2 hA0 hc0
      have e2 := mul_le_mul hH1 hH2 hH0 hc0
      have e3 : c * (1 / p.h * J) = c / p.h * J := by ring
      rw [e3] at e1
      nlinarith [mul_nonneg hA0 hH0]
    refine (ENNReal.ofReal_le_ofReal hfinal).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (mul_nonneg hc0 (hk_nonneg _ _)),
      ENNReal.ofReal_mul (by positivity), hJ,
      ofReal_integral_eq_lintegral_ofReal hpi (ae_of_all _ fun _ => hk_nonneg _ _),
      ← lintegral_indicator (show MeasurableSet (cell p i) from measurableSet_Ioc)]
    gcongr with y'
    by_cases hy' : y' ∈ cell p i
    · rw [indicator_of_mem hy', hI, indicator_of_mem]
      constructor <;> simp only <;> linarith [hy'.1, hy'.2, hi.1, hi.2]
    · rw [indicator_of_notMem hy']; exact bot_le
  calc _ ≤ ∫⁻ y, (ENNReal.ofReal (c / p.h) * (∫⁻ y', I (y, y')) +
        ENNReal.ofReal (c * heatKernel (t - s) (x - y))) :=
        lintegral_mono fun y => (lintegral_mono (hpt y)).trans (by simp)
    _ = ENNReal.ofReal (c / p.h) * ENNReal.ofReal (2 * p.h) + ENNReal.ofReal c := by
        have hm : Measurable fun y => ENNReal.ofReal (c * heatKernel (t - s) (x - y)) :=
          (((hk_cont _).measurable.comp (measurable_const.sub measurable_id)).const_mul
              c).ennreal_ofReal
        rw [lintegral_add_right _ hm,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hII, ← ofReal_integral_eq_lintegral_ofReal
          ((hk_integrable _ _).const_mul c) (ae_of_all _ fun _ => mul_nonneg hc0 (hk_nonneg _ _)),
          integral_const_mul, hk_integral ha, mul_one]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hc0]
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : c / p.h * (2 * p.h) = 2 * c := by field_simp
        have e2 : 8 / Real.sqrt (t - s) = 8 * c := by rw [hc]; ring
        rw [e1, e2]; linarith
/-- pointwise domination once the mesh is finer than `t - s` -/
private lemma sd_S_dom (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hβ : Continuous β)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) (h0 : 0 ≤ β 0)
    (h1 : β 1 ≤ 0) {p : Par} (hp : p.Ok Lp) (t : ℝ≥0) (x : ℝ) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t)
    (h2 : p.h ^ 2 ≤ t - s) (h3 : p.τ ≤ t - s) (y : ℝ) (ω : ℕ → ℝ) :
    |sdS w p f β t x (s, y) ω| ≤ 4 * heatKernel (4 * (t - s)) (x - y) := by
  have ha : 0 < t - s := by linarith [hs.2]
  have hu := sd_wf_mem (uu_mem (w := w) hf hfm hβ hL h0 h1 hp s.toNNReal y ω)
  have hH : |noiseIntegrand (uu w p f β) t x (s, y) ω| ≤ 4 * heatKernel (4 * (t - s)) (x - y) := by
    rw [noiseIntegrand, indicator_of_mem (⟨hs.1, hs.2.le⟩ : s ∈ Ioc (0 : ℝ) t), one_mul, abs_mul,
      abs_of_nonneg (hk_nonneg _ _), abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_right (hk_nonneg _ _) hu.2).trans
      (sd_ker_dom ha le_rfl (by linarith) (by simpa using ha.le))
  have hH0 : 0 ≤ noiseIntegrand (uu w p f β) t x (s, y) ω := by
    rw [noiseIntegrand, indicator_of_mem (⟨hs.1, hs.2.le⟩ : s ∈ Ioc (0 : ℝ) t), one_mul]
    exact mul_nonneg (hk_nonneg _ _) hu.1
  obtain ⟨k, hk⟩ := sd_exk hp.τ_pos hs.1
  obtain ⟨i, hi⟩ := sd_exi hp.h_pos y
  have hq : (s, y) ∈ tcell p k i := ⟨hk, hi⟩
  have hA : ∃ A, 0 ≤ A ∧ A ≤ 4 * heatKernel (4 * (t - s)) (x - y) ∧
      sdS w p f β t x (s, y) ω = A - noiseIntegrand (uu w p f β) t x (s, y) ω := by
    refine ⟨_, ?_, ?_, by
      rw [sdS, sd_eval p hp.τ_pos hp.h_pos _ hq fun c => sda w p f β t x c.1 c.2 ω]⟩
    · split_ifs
      · unfold sda; split_ifs
        · exact mul_nonneg (by have := hp.h_pos; positivity) (integral_nonneg fun y =>
            mul_nonneg (hk_nonneg _ _) (sg_nonneg hp.κ_nonneg (st_mem hf hfm hβ hL h0 h1 hp k y ω)))
        · exact le_rfl
      · exact le_rfl
    · have hpos : 0 ≤ 4 * heatKernel (4 * (t - s)) (x - y) := mul_nonneg (by norm_num)
          (hk_nonneg _ _)
      split_ifs
      · unfold sda; split_ifs
        · refine (le_abs_self _).trans (sd_avg hp.h_pos i _ fun y' hy' => ?_)
          have hm := st_mem (w := w) hf hfm hβ hL h0 h1 hp k y' ω
          have hs0 := sg_nonneg hp.κ_nonneg hm
          rw [abs_mul, abs_of_nonneg (hk_nonneg _ _), abs_of_nonneg hs0]
          refine (mul_le_of_le_one_right (hk_nonneg _ _) (by linarith [(sg_le (κ :=
              p.κ) hm).2])).trans
            (sd_ker_dom ha (by linarith [hk.1]) (by linarith [hk.2]) ?_)
          refine le_trans ?_ h2
          rw [sq_le_sq, abs_of_pos hp.h_pos, abs_le]
          constructor <;> linarith [hy'.1, hy'.2, hi.1, hi.2]
        · exact hpos
      · exact hpos
  obtain ⟨A, hA0, hA1, hA2⟩ := hA
  rw [hA2, abs_le]
  constructor <;> linarith [(abs_le.1 hH).2]
private lemma sd_sqrt_fin {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ s in Ioo 0 t, ENNReal.ofReal (8 / Real.sqrt (t - s)) ≠ ⊤ := by
  have h := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (r := -(1 / 2))
    (by norm_num)).comp_sub_left t).symm
  rw [sub_zero, sub_self, intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at h
  have h2 : IntegrableOn (fun s => 8 / Real.sqrt (t - s)) (Ioo 0 t) := by
    refine IntegrableOn.congr_fun ((h.mono_set Ioo_subset_Ioc_self).const_mul 8) (fun s hs => ?_)
      measurableSet_Ioo
    have : 0 < t - s := by linarith [hs.2]
    change 8 * (t - s) ^ (-(1 / 2) : ℝ) = 8 / Real.sqrt (t - s)
    rw [Real.rpow_neg this.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  exact h2.lintegral_lt_top.ne
private lemma sd_cover (Lp : ℝ) (t : ℝ≥0) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) (y : ℝ) :
    ∀ᶠ n in atTop, ∃ k i, (s, y) ∈ tcell (par Lp n) k i ∧
      (k, i) ∈ Finset.range ⌊(t : ℝ) / (par Lp n).τ⌋₊ ×ˢ box (par Lp n) ∧
      k < ⌊(t : ℝ) / (par Lp n).τ⌋₊ := by
  have ha : 0 < t - s := by linarith [hs.2]
  filter_upwards [(sd_tau_lim Lp).eventually_le_const ha, eventually_ge_atTop ⌈|y|⌉₊] with n n1 n2
  have hp := par_ok Lp n
  obtain ⟨k, hk⟩ := sd_exk hp.τ_pos hs.1
  obtain ⟨i, hi⟩ := sd_exi hp.h_pos y
  have hK : k < ⌊(t : ℝ) / (par Lp n).τ⌋₊ := by
    refine (Nat.le_floor_iff (div_nonneg t.coe_nonneg hp.τ_pos.le)).2 ?_
    change ((k + 1 : ℕ) : ℝ) ≤ _
    rw [le_div_iff₀ hp.τ_pos]; push_cast; linarith [hk.1]
  refine ⟨k, i, ⟨hk, hi⟩, Finset.mem_product.2 ⟨Finset.mem_range.2 hK, ?_⟩, hK⟩
  have hy : |y| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast n2)
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : (par Lp n).h = 1 / ((n : ℝ) + 1) := rfl
  rw [h1, mul_one_div, mul_one_div] at hi
  have c1 := (div_lt_iff₀ hN).1 hi.1
  have c2 := (le_div_iff₀ hN).1 hi.2
  have c3 := (abs_le.1 hy)
  have c4 : (i : ℝ) < ((n : ℝ) + 1) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right c3.2 hN.le]
  have c5 : -((n : ℝ) + 1) ^ 2 < i + 1 := by nlinarith [mul_le_mul_of_nonneg_right c3.1 hN.le]
  have c6 : i < ((n : ℤ) + 1) ^ 2 := by exact_mod_cast c4
  have c7 : -((n : ℤ) + 1) ^ 2 < i + 1 := by exact_mod_cast c5
  rw [box, Finset.mem_Ico]
  simp only [par]; push_cast
  constructor <;> omega
private lemma sd_S_pt1 (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hβ : Continuous β)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) (h0 : 0 ≤ β 0)
    (h1 : β 1 ≤ 0) {p : Par} (hp : p.Ok Lp) (t : ℝ≥0) (x : ℝ) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t)
        (y : ℝ)
    {ε : ℝ} (hε : 0 < ε) (n1 : p.h ^ 2 ≤ t - s) (n2 : p.τ ≤ t - s) {k : ℕ} {i : ℤ}
    (hq : (s, y) ∈ tcell p k i) (hki : (k, i) ∈ Finset.range ⌊(t : ℝ) / p.τ⌋₊ ×ˢ box p)
    (hk : k < ⌊(t : ℝ) / p.τ⌋₊)
    (hker : ∀ r z', |r - (t - s)| ≤ p.τ → |z' - (x - y)| ≤ p.h →
      |heatKernel r z' - heatKernel (t - s) (x - y)| ≤ ε / 3)
    (n5 : heatKernel (t - s) (x - y) * p.h ≤ ε / 3) (hκ : 1 / p.κ = p.h)
    (n6 : ∀ (s' : ℝ≥0) (y' : ℝ), |(s' : ℝ) - s.toNNReal| ≤ p.τ → |y' - y| ≤ p.h →
      ∫⁻ ω, ENNReal.ofReal |wfNoise (uu w p f β s' y' ω) -
          wfNoise (uu w p f β s.toNNReal y ω)| ∂gI ≤
        ENNReal.ofReal (ε / 3 / heatKernel (t - s) (x - y)))
    (hst : Measurable fun q : ℝ × (ℕ → ℝ) => st w p f β k q.1 q.2)
    (hu : Measurable (uu w p f β s.toNNReal y)) :
    ∫⁻ ω, ENNReal.ofReal (sdS w p f β t x (s, y) ω ^ 2) ∂gI ≤
      ENNReal.ofReal (4 * heatKernel (4 * (t - s)) (x - y) * ε) := by
  have ha : 0 < t - s := by linarith [hs.2]
  have hh := hp.h_pos
  set Q := heatKernel (t - s) (x - y) with hQ
  have hQ0 : 0 < Q := hk_pos ha _
  have hum := fun y ω => uu_mem (w := w) hf hfm hβ hL h0 h1 hp s.toNNReal y ω
  have hsm := fun y' ω => st_mem (w := w) hf hfm hβ hL h0 h1 hp k y' ω
  have hκ0 : 0 < p.κ := by
    by_contra hc
    have := div_nonpos_of_nonneg_of_nonpos zero_le_one (not_lt.1 hc)
    linarith
  set g : ℝ × (ℕ → ℝ) → ℝ := fun q => heatKernel (t - k * p.τ) (x - q.1) *
    sg p.κ (st w p f β k q.1 q.2) with hg
  have hgm : Measurable g := ((hk_cont _).measurable.comp (measurable_const.sub measurable_fst)).mul
    ((sd_sg_cont _).measurable.comp hst)
  set θ : ℝ × (ℕ → ℝ) → ℝ := fun q => g q - Q * wfNoise (uu w p f β s.toNNReal y q.2) with hθ
  have hθm : Measurable θ :=
      hgm.sub ((sd_wf_cont.measurable.comp (hu.comp measurable_snd)).const_mul Q)
  have hvol : volume (cell p i) = ENNReal.ofReal p.h := by
    rw [cell, Real.volume_Ioc]; congr 1; ring
  have hfin : volume (cell p i) ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  have hr : 0 < t - k * p.τ := by linarith [hq.1.1]
  have hgi : ∀ ω, IntegrableOn (fun y' => g (y', ω)) (cell p i) := fun ω => by
    refine Measure.integrableOn_of_bounded (M := 1 / Real.sqrt (t - k * p.τ)) hfin
      (hgm.comp measurable_prodMk_right).aestronglyMeasurable (ae_of_all _ fun y' => ?_)
    have a1 := sg_nonneg hp.κ_nonneg (hsm y' ω)
    have a2 := (sg_le (κ := p.κ) (hsm y' ω)).2
    rw [hg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg a1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans (sd_ker_sqrt hr _)
  have e : ∀ ω, sdS w p f β t x (s, y) ω = (1 / p.h) * ∫ y' in cell p i, θ (y', ω) := fun ω => by
    rw [sdS, sd_eval p hp.τ_pos hh _ hq fun c => sda w p f β t x c.1 c.2 ω, ite_eq_left hki, sda,
        ite_eq_left hk,
      noiseIntegrand, indicator_of_mem (⟨hs.1, hs.2.le⟩ : s ∈ Ioc (0 : ℝ) t), one_mul]
    simp only [hθ]
    rw [integral_sub (hgi ω) (integrableOn_const hfin), setIntegral_const, Measure.real, hvol,
      ENNReal.toReal_ofReal hh.le, smul_eq_mul, mul_sub, ← mul_assoc, one_div_mul_cancel hh.ne',
          one_mul]
  have hin : ∀ y' ∈ cell p i, ∫⁻ ω, ENNReal.ofReal |θ (y', ω)| ∂gI ≤ ENNReal.ofReal ε := by
    intro y' hy'
    let s' : ℝ≥0 := ⟨k * p.τ, mul_nonneg k.cast_nonneg hp.τ_pos.le⟩
    have hyy : |y' - y| ≤ p.h := by
      rw [abs_le]; constructor <;> linarith [hy'.1, hy'.2, hq.2.1, hq.2.2]
    have b1 := n6 s' y' (by
      rw [Real.coe_toNNReal _ hs.1.le, abs_le]
      change _ ≤ (k : ℝ) * p.τ - s ∧ (k : ℝ) * p.τ - s ≤ _
      constructor <;> linarith [hq.1.1, hq.1.2, hp.τ_pos]) hyy
    have b2 := hker (t - k * p.τ) (x - y') (by
      rw [abs_le]; constructor <;> linarith [hq.1.1, hq.1.2, hp.τ_pos]) (by
      rw [show x - y' - (x - y) = -(y' - y) by ring, abs_neg]; exact hyy)
    have b3 : ∀ ω, |θ (y', ω)| ≤ 2 * (ε / 3) + Q * |wfNoise (uu w p f β s' y' ω) -
        wfNoise (uu w p f β s.toNNReal y ω)| := fun ω => by
      rw [sd_st_uu hp.τ_pos k s' rfl]
      have a1 := sg_nonneg hp.κ_nonneg (hsm y' ω)
      have a2 := (sg_le (κ := p.κ) (hsm y' ω)).2
      have a3 := sg_close hκ0 (hsm y' ω)
      rw [hκ] at a3
      simp only [hθ, hg]
      generalize sg p.κ (st w p f β k y' ω) = S at a1 a2 a3 ⊢
      generalize wfNoise (st w p f β k y' ω) = V at a3 ⊢
      generalize wfNoise (uu w p f β s.toNNReal y ω) = V0
      generalize heatKernel (t - k * p.τ) (x - y') = H at b2 ⊢
      rw [show H * S - Q * V0 = (H - Q) * S + (Q * (S - V) + Q * (V - V0)) by ring]
      have c1 : |(H - Q) * S| ≤ ε / 3 := by
        rw [abs_mul, abs_of_nonneg a1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans b2
      have c2 : |Q * (S - V)| ≤ ε / 3 := by
        rw [abs_mul, abs_of_pos hQ0, abs_sub_comm]
        exact (mul_le_mul_of_nonneg_left a3 hQ0.le).trans n5
      have c3 : |Q * (V - V0)| = Q * |V - V0| := by rw [abs_mul, abs_of_pos hQ0]
      linarith [abs_add_le ((H - Q) * S) (Q * (S - V) + Q * (V - V0)),
        abs_add_le (Q * (S - V)) (Q * (V - V0))]
    calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (2 * (ε / 3)) + ENNReal.ofReal Q * ENNReal.ofReal
          |wfNoise (uu w p f β s' y' ω) - wfNoise (uu w p f β s.toNNReal y ω)|) ∂gI :=
          lintegral_mono fun ω => by
            rw [← ENNReal.ofReal_mul hQ0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (b3 ω)
      _ ≤ ENNReal.ofReal (2 * (ε / 3)) + ENNReal.ofReal Q * ENNReal.ofReal (ε / 3 / Q) := by
          rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          simp only [lintegral_const, measure_univ, mul_one]
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul hQ0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; field_simp; ring
  have h2 : ∫⁻ ω, ENNReal.ofReal |sdS w p f β t x (s, y) ω| ∂gI ≤ ENNReal.ofReal ε := by
    calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (1 / p.h) *
            ∫⁻ y' in cell p i, ENNReal.ofReal |θ (y', ω)|) ∂gI :=
          lintegral_mono fun ω => by
            rw [e ω, abs_mul, abs_of_pos (by positivity), ENNReal.ofReal_mul (by positivity)]
            gcongr
            simpa [Real.eNorm_eq_ofReal_abs] using eNorm_integral_le_lintegral_eNorm
              (μ := volume.restrict (cell p i)) (fun y' => θ (y', ω))
      _ = ENNReal.ofReal (1 / p.h) * ∫⁻ y' in cell p i, ∫⁻ ω, ENNReal.ofReal |θ (y', ω)| ∂gI := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap]
          exact (hθm.comp measurable_swap).norm.ennreal_ofReal.aemeasurable
      _ ≤ ENNReal.ofReal (1 / p.h) * (ENNReal.ofReal ε * ENNReal.ofReal p.h) := by
          gcongr
          refine (setLIntegral_mono' (s := cell p i) measurableSet_Ioc hin).trans ?_
          rw [setLIntegral_const, hvol]
      _ = _ := by
          rw [← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_mul (by positivity),
            show 1 / p.h * (ε * p.h) = ε by field_simp]
  have hM0 : 0 ≤ 4 * heatKernel (4 * (t - s)) (x - y) := mul_nonneg (by norm_num) (hk_nonneg _ _)
  rw [ENNReal.ofReal_mul hM0]
  refine le_trans ?_ (mul_le_mul_right h2 _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [← ENNReal.ofReal_mul hM0]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (sd_S_dom hf hfm hβ hL h0 h1 hp t x s hs n1 n2 y ω)
    (abs_nonneg _)
private lemma sd_S_pt (hw : IsWN w) (C : ℝ → ℝ) (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hβ : Continuous β)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) (h0 : 0 ≤ β 0)
    (h1 : β 1 ≤ 0)
    (hmod : ∀ (n : ℕ) (T : ℝ) (t t' : ℝ≥0) (x x' : ℝ), (t : ℝ) ≤ T → (t' : ℝ) ≤ T →
        ∫ ω, ((uu w (par Lp n) f β t x ω - ha t f x) - (uu w (par Lp n) f β t' x' ω -
            ha t' f x')) ^ 16
          ∂gI ≤ C T * (Real.sqrt |(t : ℝ) - t'| + |x - x'| + Real.sqrt (par Lp n).τ) ^ 8)
    (t : ℝ≥0) (x : ℝ) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) (y : ℝ) :
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (sdS w (par Lp n) f β t x (s, y) ω ^ 2) ∂gI) atTop
      (𝓝 0) := by
  have ha : 0 < t - s := by linarith [hs.2]
  set M := 4 * heatKernel (4 * (t - s)) (x - y) with hM
  have hM0 : 0 < M := mul_pos (by norm_num) (hk_pos (by linarith) _)
  set Q := heatKernel (t - s) (x - y) with hQ
  have hQ0 : 0 < Q := hk_pos ha _
  have hreal : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∫⁻ ω, ENNReal.ofReal (sdS w (par Lp n) f β t x (s, y) ω ^ 2) ∂gI ≤ ENNReal.ofReal (M * ε) :=
          by
    intro ε hε
    obtain ⟨δ, hδ, hker⟩ := sd_ker_ev ha (x - y) (ε := ε / 3) (by positivity)
    have hκ : Tendsto (fun n => Q * (par Lp n).h) atTop (𝓝 0) := by
      simpa using (sd_h_lim Lp).const_mul Q
    have l1 : Tendsto (fun n => (par Lp n).h ^ 2) atTop (𝓝 0) := by
      simpa using (sd_h_lim Lp).pow 2
    filter_upwards [l1.eventually_le_const ha, (sd_tau_lim Lp).eventually_le_const ha,
      (sd_tau_lim Lp).eventually_le_const hδ, (sd_h_lim Lp).eventually_le_const hδ,
      hκ.eventually_le_const (show 0 < ε / 3 by positivity),
      sd_key hw C hf hfm hβ hL h0 h1 hmod sd_wf_cont s.toNNReal y (ε := ε / 3 / Q) (by positivity),
      sd_cover Lp t s hs y] with n n1 n2 n3 n4 n5 n6 n7
    have hp := par_ok Lp n
    obtain ⟨k, i, hq, hki, hk⟩ := n7
    have hu := sd_uu_m (w := w) hw hf hβ hp
    have hst := st_meas hw hf hβ hp k
    exact sd_S_pt1 hf hfm hβ hL h0 h1 hp t x s hs y hε n1 n2 hq hki hk
      (fun r z' hr hz => hker r z' (hr.trans n3) (hz.trans n4)) n5 rfl n6 hst (hu _ _)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hne
  · simp
  have hε' := ENNReal.toReal_pos hε.ne' hne
  filter_upwards [hreal (ε.toReal / M) (by positivity)] with n hn
  rw [mul_div_cancel₀ _ hM0.ne', ENNReal.ofReal_toReal hne] at hn
  exact hn
private lemma sd_noise (hw : IsWN w) (C : ℝ → ℝ) (hf : Continuous f) (hfm : ∀ x,
    f x ∈ Icc (0 : ℝ) 1)
    (hβ : Continuous β)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) (h0 : 0 ≤ β 0)
    (h1 : β 1 ≤ 0)
    (hmod : ∀ (n : ℕ) (T : ℝ) (t t' : ℝ≥0) (x x' : ℝ), (t : ℝ) ≤ T → (t' : ℝ) ≤ T →
        ∫ ω, ((uu w (par Lp n) f β t x ω - ha t f x) - (uu w (par Lp n) f β t' x' ω -
            ha t' f x')) ^ 16
          ∂gI ≤ C T * (Real.sqrt |(t : ℝ) - t'| + |x - x'| + Real.sqrt (par Lp n).τ) ^ 8)
    (t : ℝ≥0) (x : ℝ) (_ht : 0 < (t : ℝ)) :
    Tendsto (fun n => ∫⁻ ω, ∫⁻ q, ENNReal.ofReal (((∑ c ∈ Finset.range ⌊(t : ℝ) / (par Lp n).τ⌋₊ ×ˢ
      box (par Lp n), sda w (par Lp n) f β t x c.1 c.2 ω *
        (tcell (par Lp n) c.1 c.2).indicator (fun _ => 1) q) -
          noiseIntegrand (uu w (par Lp n) f β) t x q ω) ^ 2) ∂volume ∂gI) atTop (𝓝 0) := by
  have hm : ∀ n, Measurable fun q : (ℝ × ℝ) × (ℕ → ℝ) =>
      ENNReal.ofReal (sdS w (par Lp n) f β t x q.1 q.2 ^ 2) := fun n =>
    ((sd_S_meas hw hf hβ (par_ok Lp n) t x).pow_const 2).ennreal_ofReal
  have key := sd_dct t (fun n q => ∫⁻ ω, ENNReal.ofReal (sdS w (par Lp n) f β t x q ω ^ 2) ∂gI)
    (fun n => (hm n).lintegral_prod_right') (fun s => ENNReal.ofReal (8 / Real.sqrt (t - s)))
    (sd_sqrt_fin t.2) (fun n s hs => sd_S_fib hf hfm hβ hL h0 h1 (par_ok Lp n) t x s hs)
    (fun s y => ENNReal.ofReal (16 / Real.sqrt (4 * (t - s)) * heatKernel (4 * (t - s)) (x - y)))
    (fun s hs => ((hk_integrable _ _).const_mul _).lintegral_lt_top.ne) (fun s hs => ?_)
    (fun s hs y => sd_S_pt hw C hf hfm hβ hL h0 h1 hmod t x s hs y)
  · refine key.congr fun n => ?_
    have e1 := lintegral_lintegral_swap (μ := gI) (ν := (volume : Measure (ℝ × ℝ)))
      (f := fun ω q => ENNReal.ofReal (sdS w (par Lp n) f β t x q ω ^ 2))
      ((hm n).comp measurable_swap).aemeasurable
    refine Eq.trans ?_ e1.symm
    have h0t : ∀ᵐ q : ℝ × ℝ, q.1 ≠ t := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (t : ℝ))
    rw [← lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
    refine lintegral_congr_ae (h0t.mono fun q hq => ?_)
    by_cases h : q ∈ Ioo (0 : ℝ) t ×ˢ (univ : Set ℝ)
    · simp only [indicator_of_mem h]
    · simp only [indicator_of_notMem h]
      have : q.1 ∉ Ioc (0 : ℝ) t := fun h' => h ⟨⟨h'.1, lt_of_le_of_ne h'.2 hq⟩, trivial⟩
      simp [sd_S_zero (w := w) (f := f) (β := β) (par_ok Lp n) t x q _ this]
  · have ha : 0 < t - s := by linarith [hs.2]
    have l1 : Tendsto (fun n => (par Lp n).h ^ 2) atTop (𝓝 0) := by
      simpa using (sd_h_lim Lp).pow 2
    filter_upwards [l1.eventually_le_const ha,
        (sd_tau_lim Lp).eventually_le_const ha] with n n1 n2 y
    have hpp := par_ok Lp n
    calc _ ≤ ∫⁻ _ : ℕ → ℝ, ENNReal.ofReal (16 / Real.sqrt (4 * (t - s)) *
          heatKernel (4 * (t - s)) (x - y)) ∂gI :=
              lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (by
            have b := sd_S_dom (w := w) hf hfm hβ hL h0 h1 hpp t x s hs n1 n2 y ω
            have b2 := pow_le_pow_left₀ (abs_nonneg _) b 2
            rw [sq_abs] at b2
            have b3 := hk_le_one_div_sqrt (t := 4 * (t - s)) (by linarith) (x - y)
            have b4 := mul_le_mul_of_nonneg_right b3 (hk_nonneg (4 * (t - s)) (x - y))
            refine b2.trans ?_
            calc _ = 16 * (heatKernel (4 * (t - s)) (x - y) * heatKernel (4 * (t - s)) (x - y)) :=
                by
                  ring
              _ ≤ 16 * (1 / Real.sqrt (4 * (t - s)) * heatKernel (4 * (t - s)) (x - y)) :=
                  by linarith
              _ = _ := by ring)
      _ = _ := by simp
/-- the drift error as a space-time density -/
private noncomputable def sdE (w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ) (p : Par) (f β : ℝ → ℝ) (t : ℝ≥0)
    (x : ℝ) (q : ℝ × ℝ) (ω : ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.range ⌊(t : ℝ) / p.τ⌋₊, (Ioc (k * p.τ) ((k +
      1) * p.τ)).indicator (fun _ => (1 : ℝ)) q.1 *
    (heatKernel (t - k * p.τ) (x - q.2) * β (st w p f β k q.2 ω))) -
      heatKernel (t - q.1) (x - q.2) * β (uu w p f β q.1.toNNReal q.2 ω)
private lemma sd_E_eval {p : Par} (hτ : 0 < p.τ) (t : ℝ≥0) (x s y : ℝ) (ω : ℕ → ℝ) {k : ℕ}
    (hk : s ∈ Ioc (k * p.τ) ((k + 1) * p.τ)) : sdE w p f β t x (s, y) ω =
      (if k < ⌊(t : ℝ) / p.τ⌋₊ then heatKernel (t - k * p.τ) (x -
          y) * β (st w p f β k y ω) else 0) -
        heatKernel (t - s) (x - y) * β (uu w p f β s.toNNReal y ω) := by
  unfold sdE
  congr 1
  have e : ∀ j : ℕ, (Ioc (j * p.τ) ((j + 1) * p.τ)).indicator (fun _ => (1 : ℝ)) s *
      (heatKernel (t - j * p.τ) (x - y) * β (st w p f β j y ω)) =
      if j = k then heatKernel (t - j * p.τ) (x - y) * β (st w p f β j y ω) else 0 := fun j => by
    by_cases hj : s ∈ Ioc (j * p.τ) ((j + 1) * p.τ)
    · have h1 : (j : ℤ) = (k : ℤ) := sd_uniq hτ (by push_cast; exact hj) (by push_cast; exact hk)
      have h2 : j = k := by exact_mod_cast h1
      rw [indicator_of_mem hj, one_mul, ite_eq_left h2]
    · rw [indicator_of_notMem hj, zero_mul, ite_eq_right]
      rintro rfl
      exact hj hk
  simp only [e, Finset.sum_ite_eq', Finset.mem_range]
private lemma sd_E_meas (hw : IsWN w) (hf : Continuous f) (hβ : Continuous β) {p : Par}
    (hp : p.Ok Lp) (t : ℝ≥0) (x : ℝ) :
    Measurable fun q : (ℝ × ℝ) × (ℕ → ℝ) => sdE w p f β t x q.1 q.2 := by
  have h2 : Measurable fun q : (ℝ × ℝ) × (ℕ → ℝ) => ∑ k ∈ Finset.range ⌊(t : ℝ) / p.τ⌋₊,
      (Ioc (k * p.τ) ((k + 1) * p.τ)).indicator (fun _ => (1 : ℝ)) q.1.1 *
        (heatKernel (t - k * p.τ) (x - q.1.2) * β (st w p f β k q.1.2 q.2)) := by
    refine Finset.measurable_sum _ fun k _ => Measurable.mul ?_ (Measurable.mul ?_ ?_)
    · exact (measurable_const.indicator measurableSet_Ioc).comp measurable_fst.fst
    · exact (hk_cont _).measurable.comp (measurable_const.sub measurable_fst.snd)
    · have h := st_meas (w := w) hw hf hβ hp k
      generalize st w p f β k = v at h ⊢
      exact hβ.measurable.comp (h.comp (measurable_fst.snd.prodMk measurable_snd))
  have h3 : Measurable fun q : (ℝ × ℝ) × (ℕ → ℝ) => heatKernel (t - q.1.1) (x - q.1.2) *
      β (uu w p f β q.1.1.toNNReal q.1.2 q.2) := by
    refine (hk_meas.comp ((measurable_const.sub measurable_fst.fst).prodMk
      (measurable_const.sub measurable_fst.snd))).mul (hβ.measurable.comp ?_)
    have h := uu_meas (w := w) (f := f) (β := β) hw hf hβ hp
    generalize uu w p f β = v at h ⊢
    exact h.comp ((measurable_fst.fst.real_toNNReal.prodMk measurable_fst.snd).prodMk
        measurable_snd)
  exact h2.sub h3
private lemma sd_Ioo (t : ℝ) : (volume : Measure (ℝ × ℝ)).restrict (Ioo 0 t ×ˢ univ) =
    volume.restrict (Ioc 0 t ×ˢ univ) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    restrict_Ioo_eq_restrict_Ioc]
private lemma sd_E_int (hw : IsWN w) (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hβ : Continuous β)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) (h0 : 0 ≤ β 0)
    (h1 : β 1 ≤ 0) (hb : ∀ z ∈ Icc (0 : ℝ) 1, |β z| ≤ Cb) {p : Par} (hp : p.Ok Lp) (t : ℝ≥0) (x : ℝ)
    (ω : ℕ → ℝ) : sdD w p f β t x ω = ∫ q in Ioc (0 : ℝ) t ×ˢ univ, sdE w p f β t x q ω := by
  have hum := uu_meas (w := w) (f := f) (β := β) hw hf hβ hp
  have i1 : IntegrableOn (fun q : ℝ × ℝ => heatKernel (t - q.1) (x - q.2) *
      β (uu w p f β q.1.toNNReal q.2 ω)) (Ioc (0 : ℝ) t ×ˢ univ) := by
    refine Integrable.mono' (sd_ker_int t x Cb) ?_ (ae_of_all _ fun q => ?_)
    · refine Measurable.aestronglyMeasurable ((hk_meas.comp ((measurable_const.sub
        measurable_fst).prodMk (measurable_const.sub measurable_snd))).mul (hβ.measurable.comp ?_))
      generalize uu w p f β = v at hum ⊢
      exact hum.comp ((measurable_fst.real_toNNReal.prodMk measurable_snd).prodMk measurable_const)
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hk_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (hb _ (uu_mem hf hfm hβ hL h0 h1 hp _ _ _)) (hk_nonneg _ _)
  have i2 : ∀ k : ℕ, Integrable (fun y => heatKernel (t - k * p.τ) (x - y) *
      β (st w p f β k y ω)) := fun k => by
    refine Integrable.mono' ((hk_integrable (t -
        k * p.τ) x).mul_const Cb) ?_ (ae_of_all _ fun y => ?_)
    · exact (((hk_cont _).measurable.comp (measurable_const.sub measurable_id)).mul
        (hβ.measurable.comp ((st_meas hw hf hβ hp k).comp
            measurable_prodMk_right))).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hk_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (hb _ (st_mem hf hfm hβ hL h0 h1 hp _ _ _)) (hk_nonneg _ _)
  have i3 : ∀ k : ℕ, Integrable (fun s => (Ioc (k * p.τ) ((k + 1) * p.τ)).indicator
      (fun _ => (1 : ℝ)) s) (volume.restrict (Ioc (0 : ℝ) t)) := fun k =>
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  have hμ : (volume : Measure (ℝ × ℝ)).restrict (Ioc (0 : ℝ) t ×ˢ univ) =
      (volume.restrict (Ioc (0 : ℝ) t)).prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have i4 : ∀ k : ℕ, IntegrableOn (fun q : ℝ × ℝ => (Ioc (k * p.τ) ((k + 1) * p.τ)).indicator
      (fun _ => (1 : ℝ)) q.1 * (heatKernel (t - k * p.τ) (x - q.2) * β (st w p f β k q.2 ω)))
      (Ioc (0 : ℝ) t ×ˢ univ) := fun k => by
    rw [IntegrableOn, hμ]; exact (i3 k).mul_prod (i2 k)
  unfold sdE sdD dr
  rw [integral_sub (integrable_finsetSum _ fun k _ => i4 k) i1,
      integral_finsetSum _ fun k _ => i4 k]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hr := sd_r_ge hp.τ_pos t.coe_nonneg (Finset.mem_range.1 hk)
  rw [hμ, integral_prod_mul (μ := volume.restrict (Ioc (0 : ℝ) t)) (ν := volume)
    (fun s => (Ioc (k * p.τ) ((k + 1) * p.τ)).indicator (fun _ => (1 : ℝ)) s)
    (fun y => heatKernel (t - k * p.τ) (x - y) * β (st w p f β k y ω))]
  congr 1
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.2 (Ioc_subset_Ioc (mul_nonneg k.cast_nonneg hp.τ_pos.le) hr), setIntegral_const,
    Real.volume_real_Ioc_of_le (by nlinarith [hp.τ_pos])]
  simp only [smul_eq_mul, mul_one]; ring
private lemma sd_E_le (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hβ : Continuous β)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) (h0 : 0 ≤ β 0)
    (h1 : β 1 ≤ 0) (hb : ∀ z ∈ Icc (0 : ℝ) 1, |β z| ≤ Cb) {p : Par} (hp : p.Ok Lp) (t : ℝ≥0) (x : ℝ)
    (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) (y : ℝ) (ω : ℕ → ℝ) : ∃ k : ℕ, s ∈ Ioc (k * p.τ) ((k +
        1) * p.τ) ∧
      0 < t - k * p.τ ∧ |sdE w p f β t x (s, y) ω| ≤
        Cb * (heatKernel (t - k * p.τ) (x - y) + heatKernel (t - s) (x - y)) := by
  have hC : 0 ≤ Cb := (abs_nonneg _).trans (hb 0 (by simp))
  obtain ⟨k, hk⟩ := sd_exk hp.τ_pos hs.1
  refine ⟨k, hk, by linarith [hk.1, hs.2], ?_⟩
  rw [sd_E_eval hp.τ_pos t x s y ω hk]
  have a1 := hb _ (st_mem (w := w) hf hfm hβ hL h0 h1 hp k y ω)
  have a2 := hb _ (uu_mem (w := w) hf hfm hβ hL h0 h1 hp s.toNNReal y ω)
  have k1 := hk_nonneg (t - k * p.τ) (x - y)
  have k2 := hk_nonneg (t - s) (x - y)
  have b2 : |heatKernel (t - s) (x - y) * β (uu w p f β s.toNNReal y ω)| ≤
      Cb * heatKernel (t - s) (x - y) := by
    rw [abs_mul, abs_of_nonneg k2, mul_comm]; exact mul_le_mul_of_nonneg_right a2 k2
  have b1 : |if k < ⌊(t : ℝ) / p.τ⌋₊ then heatKernel (t - k * p.τ) (x - y) * β (st w p f β k y ω)
      else 0| ≤ Cb * heatKernel (t - k * p.τ) (x - y) := by
    split_ifs
    · rw [abs_mul, abs_of_nonneg k1, mul_comm]; exact mul_le_mul_of_nonneg_right a1 k1
    · rw [abs_zero]; positivity
  rw [mul_add]
  exact (abs_sub _ _).trans (add_le_add b1 b2)
private lemma sd_E_fib (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hβ : Continuous β)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) (h0 : 0 ≤ β 0)
    (h1 : β 1 ≤ 0) (hb : ∀ z ∈ Icc (0 : ℝ) 1, |β z| ≤ Cb) {p : Par} (hp : p.Ok Lp) (t : ℝ≥0) (x : ℝ)
    (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) :
    ∫⁻ y, ∫⁻ ω, ENNReal.ofReal |sdE w p f β t x (s, y) ω| ∂gI ≤ ENNReal.ofReal (2 * Cb) := by
  have hC : 0 ≤ Cb := (abs_nonneg _).trans (hb 0 (by simp))
  have ha : 0 < t - s := by linarith [hs.2]
  obtain ⟨k, hk⟩ := sd_exk hp.τ_pos hs.1
  have hr : 0 < t - k * p.τ := by linarith [hk.1]
  have i1 : Integrable fun y => Cb * (heatKernel (t - k * p.τ) (x - y) + heatKernel (t - s) (x -
      y)) :=
    ((hk_integrable (t - k * p.τ) x).add (hk_integrable (t - s) x)).const_mul Cb
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (Cb * (heatKernel (t - k * p.τ) (x - y) +
        heatKernel (t - s) (x - y))) := by
        refine lintegral_mono fun y => (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
          (?_ : _ ≤ Cb * (heatKernel (t - k * p.τ) (x - y) + heatKernel (t - s) (x - y)))).trans
            (by simp)
        obtain ⟨k', hk', _, hE⟩ := sd_E_le (w := w) hf hfm hβ hL h0 h1 hb hp t x s hs y ω
        have e1 : (k' : ℤ) = (k : ℤ) := sd_uniq hp.τ_pos (by push_cast; exact hk')
          (by push_cast; exact hk)
        have e2 : k' = k := by exact_mod_cast e1
        rw [e2] at hE; exact hE
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun y =>
          mul_nonneg hC (add_nonneg (hk_nonneg _ _) (hk_nonneg _ _))), integral_const_mul,
          integral_add (hk_integrable (t - k * p.τ) x) (hk_integrable (t - s) x), hk_integral hr,
          hk_integral ha]
        congr 1; ring
private lemma sd_E_pt (hw : IsWN w) (C : ℝ → ℝ) (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hβ : Continuous β)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) (h0 : 0 ≤ β 0)
    (h1 : β 1 ≤ 0) (hb : ∀ z ∈ Icc (0 : ℝ) 1, |β z| ≤ Cb)
    (hmod : ∀ (n : ℕ) (T : ℝ) (t t' : ℝ≥0) (x x' : ℝ), (t : ℝ) ≤ T → (t' : ℝ) ≤ T →
        ∫ ω, ((uu w (par Lp n) f β t x ω - ha t f x) - (uu w (par Lp n) f β t' x' ω -
            ha t' f x')) ^ 16
          ∂gI ≤ C T * (Real.sqrt |(t : ℝ) - t'| + |x - x'| + Real.sqrt (par Lp n).τ) ^ 8)
    (t : ℝ≥0) (x : ℝ) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) (y : ℝ) :
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal |sdE w (par Lp n) f β t x (s, y) ω| ∂gI) atTop
      (𝓝 0) := by
  have hC : 0 ≤ Cb := (abs_nonneg _).trans (hb 0 (by simp))
  have ha : 0 < t - s := by linarith [hs.2]
  set Q := heatKernel (t - s) (x - y) with hQ
  have hQ0 : 0 < Q := hk_pos ha _
  have hreal : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∫⁻ ω, ENNReal.ofReal |sdE w (par Lp n) f β t x (s, y) ω| ∂gI ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨δ, hδ, hker⟩ := sd_ker_ev ha (x - y) (ε := ε / 2 / (Cb + 1)) (by positivity)
    filter_upwards [(sd_tau_lim Lp).eventually_le_const hδ,
      sd_key hw C hf hfm hβ hL h0 h1 hmod hβ s.toNNReal y (ε := ε / 2 / Q) (by positivity),
      sd_cover Lp t s hs y] with n n3 n6 n7
    have hp := par_ok Lp n
    obtain ⟨k, i, hq, hki, hk⟩ := n7
    let s' : ℝ≥0 := ⟨k * (par Lp n).τ, mul_nonneg k.cast_nonneg hp.τ_pos.le⟩
    have b1 := n6 s' y (by
      rw [Real.coe_toNNReal _ hs.1.le, abs_le]
      change _ ≤ (k : ℝ) * (par Lp n).τ - s ∧ (k : ℝ) * (par Lp n).τ - s ≤ _
      constructor <;> linarith [hq.1.1, hq.1.2, hp.τ_pos]) (by simpa using hp.h_pos.le)
    have b2 := hker (t - k * (par Lp n).τ) (x - y) (by
      refine le_trans ?_ n3
      rw [abs_le]; constructor <;> linarith [hq.1.1, hq.1.2, hp.τ_pos]) (by simpa using hδ.le)
    have b3 : ∀ ω, |sdE w (par Lp n) f β t x (s, y) ω| ≤ ε / 2 +
        Q * |β (uu w (par Lp n) f β s' y ω) - β (uu w (par Lp n) f β s.toNNReal y ω)| := fun ω => by
      rw [sd_E_eval hp.τ_pos t x s y ω hq.1, ite_eq_left hk, sd_st_uu hp.τ_pos k s' rfl]
      have a1 := hb _ (st_mem (w := w) hf hfm hβ hL h0 h1 hp k y ω)
      generalize β (st w (par Lp n) f β k y ω) = V at a1 ⊢
      generalize β (uu w (par Lp n) f β s.toNNReal y ω) = V0
      generalize heatKernel (t - k * (par Lp n).τ) (x - y) = H at b2 ⊢
      rw [show H * V - heatKernel (t - s) (x - y) * V0 = (H - Q) * V + Q * (V -
          V0) by rw [hQ]; ring]
      have c1 : |(H - Q) * V| ≤ ε / 2 := by
        rw [abs_mul]
        calc _ ≤ ε / 2 / (Cb + 1) * (Cb + 1) :=
              mul_le_mul b2 (by linarith) (abs_nonneg _) (by positivity)
          _ = _ := by field_simp
      have c3 : |Q * (V - V0)| = Q * |V - V0| := by rw [abs_mul, abs_of_pos hQ0]
      linarith [abs_add_le ((H - Q) * V) (Q * (V - V0))]
    calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (ε / 2) + ENNReal.ofReal Q * ENNReal.ofReal
          |β (uu w (par Lp n) f β s' y ω) - β (uu w (par Lp n) f β s.toNNReal y ω)|) ∂gI :=
          lintegral_mono fun ω => by
            rw [← ENNReal.ofReal_mul hQ0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (b3 ω)
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal Q * ENNReal.ofReal (ε / 2 / Q) := by
          rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          simp only [lintegral_const, measure_univ, mul_one]
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul hQ0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; field_simp; ring
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hne
  · simp
  filter_upwards [hreal ε.toReal (ENNReal.toReal_pos hε.ne' hne)] with n hn
  rwa [ENNReal.ofReal_toReal hne] at hn
private lemma sd_drift (hw : IsWN w) (C : ℝ → ℝ) (hf : Continuous f) (hfm : ∀ x,
    f x ∈ Icc (0 : ℝ) 1)
    (hβ : Continuous β)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) (h0 : 0 ≤ β 0)
    (h1 : β 1 ≤ 0) (hb : ∀ z ∈ Icc (0 : ℝ) 1, |β z| ≤ Cb)
    (hmod : ∀ (n : ℕ) (T : ℝ) (t t' : ℝ≥0) (x x' : ℝ), (t : ℝ) ≤ T → (t' : ℝ) ≤ T →
        ∫ ω, ((uu w (par Lp n) f β t x ω - ha t f x) - (uu w (par Lp n) f β t' x' ω -
            ha t' f x')) ^ 16
          ∂gI ≤ C T * (Real.sqrt |(t : ℝ) - t'| + |x - x'| + Real.sqrt (par Lp n).τ) ^ 8)
    (t : ℝ≥0) (x : ℝ) (_ht : 0 < (t : ℝ)) :
    Tendsto (fun n => ∫ ω, sdD w (par Lp n) f β t x ω ^ 2 ∂gI) atTop (𝓝 0) := by
  have hC : 0 ≤ Cb := (abs_nonneg _).trans (hb 0 (by simp))
  obtain ⟨M, hM0, hM⟩ := sd_drift_bdd (w := w) hf hfm hβ hL h0 h1 hb t x
  have hm : ∀ n, Measurable fun q : (ℝ × ℝ) × (ℕ → ℝ) =>
      ENNReal.ofReal |sdE w (par Lp n) f β t x q.1 q.2| := fun n =>
    (sd_E_meas hw hf hβ (par_ok Lp n) t x).norm.ennreal_ofReal
  have key := sd_dct t (fun n q => ∫⁻ ω, ENNReal.ofReal |sdE w (par Lp n) f β t x q ω| ∂gI)
    (fun n => (hm n).lintegral_prod_right') (fun _ => ENNReal.ofReal (2 * Cb))
    (by
      rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Ioo_lt_top.ne)
    (fun n s hs => sd_E_fib hf hfm hβ hL h0 h1 hb (par_ok Lp n) t x s hs)
    (fun s y => ENNReal.ofReal (8 * Cb * heatKernel (4 * (t - s)) (x - y)))
    (fun s hs => ((hk_integrable (4 * (t - s)) x).const_mul (8 * Cb)).lintegral_lt_top.ne)
    (fun s hs => ?_) (fun s hs y => sd_E_pt hw C hf hfm hβ hL h0 h1 hb hmod t x s hs y)
  · have k2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) key (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at k2
    have k3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp k2
    rw [ENNReal.toReal_zero] at k3
    have k4 : ∀ᶠ n in atTop, ENNReal.ofReal M * ∫⁻ q in Ioo (0 : ℝ) t ×ˢ univ,
        ∫⁻ ω, ENNReal.ofReal |sdE w (par Lp n) f β t x q ω| ∂gI < 1 :=
      k2.eventually_lt_const zero_lt_one
    refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun _ => sq_nonneg _) ?_ k3
    filter_upwards [k4] with n hn
    have hp := par_ok Lp n
    refine (ENNReal.ofReal_le_iff_le_toReal (hn.trans ENNReal.one_lt_top).ne).1 ?_
    rw [ofReal_integral_eq_lintegral_ofReal
      (sd_powint (sd_drift_meas hw hf hβ hp t x) M (hM _ hp) 2) (ae_of_all _ fun _ => sq_nonneg _)]
    have e1 := lintegral_lintegral_swap (μ := gI)
      (ν := (volume : Measure (ℝ × ℝ)).restrict (Ioo (0 : ℝ) t ×ˢ univ))
      (f := fun ω q => ENNReal.ofReal |sdE w (par Lp n) f β t x q ω|)
      ((hm n).comp measurable_swap).aemeasurable
    rw [← e1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    have e2 : ENNReal.ofReal |sdD w (par Lp n) f β t x ω| ≤ ∫⁻ q in Ioo (0 : ℝ) t ×ˢ univ,
        ENNReal.ofReal |sdE w (par Lp n) f β t x q ω| := by
      rw [sd_E_int hw hf hfm hβ hL h0 h1 hb hp t x ω, sd_Ioo]
      simpa [Real.eNorm_eq_ofReal_abs] using eNorm_integral_le_lintegral_eNorm
        (μ := volume.restrict (Ioc (0 : ℝ) t ×ˢ univ)) (fun q => sdE w (par Lp n) f β t x q ω)
    refine le_trans ?_ (mul_le_mul_right e2 _)
    rw [← ENNReal.ofReal_mul hM0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hM _ hp ω) (abs_nonneg _)
  · have ha : 0 < t - s := by linarith [hs.2]
    filter_upwards [(sd_tau_lim Lp).eventually_le_const ha] with n n2 y
    have hp := par_ok Lp n
    calc _ ≤ ∫⁻ _ : ℕ → ℝ, ENNReal.ofReal (8 * Cb * heatKernel (4 * (t - s)) (x - y)) ∂gI := by
          refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
          obtain ⟨k, hk, hr, hE⟩ := sd_E_le hf hfm hβ hL h0 h1 hb hp t x s hs y ω
          refine hE.trans ?_
          have b1 := sd_ker_dom (z := x - y) (z' := x - y) ha (show t - s ≤ t - k * (par Lp n).τ by
            linarith [hk.1]) (by linarith [hk.2]) (by simpa using ha.le)
          have b2 := sd_ker_dom (z := x - y) (z' := x - y) ha le_rfl (by linarith)
              (by simpa using ha.le)
          have b3 := mul_le_mul_of_nonneg_left (add_le_add b1 b2) hC
          refine b3.trans (le_of_eq ?_); ring
      _ = _ := by simp
end
private theorem scheme_pl {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ} (hw : IsWN w) (C : ℝ → ℝ) {f β : ℝ → ℝ}
    {Lp Cb : ℝ}
    (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hβ : Continuous β)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) (h0 : 0 ≤ β 0)
    (h1 : β 1 ≤ 0) (hb : ∀ z ∈ Icc (0 : ℝ) 1, |β z| ≤ Cb)
    (hmod : ∀ (n : ℕ) (T : ℝ) (t t' : ℝ≥0) (x x' : ℝ), (t : ℝ) ≤ T → (t' : ℝ) ≤ T →
        ∫ ω, ((uu w (par Lp n) f β t x ω - ha t f x) - (uu w (par Lp n) f β t' x' ω -
            ha t' f x')) ^ 16
          ∂gI ≤ C T * (Real.sqrt |(t : ℝ) - t'| + |x - x'| + Real.sqrt (par Lp n).τ) ^ 8)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → ℝ))) (hF : IsWhiteNoise F gI w)
    (horth : ∀ (p : Par) (Lp : ℝ), p.Ok Lp → ∀ (K : ℕ) (a : ℕ → ℤ → (ℕ → ℝ) → ℝ),
        (∀ (k : ℕ) (i : ℤ) (t : ℝ≥0), (t : ℝ) = (k : ℝ) * p.τ → Measurable[F t] (a k i)) →
        (∃ A, ∀ k i ω, |a k i ω| ≤ A) →
        ∫ ω, (∑ k ∈ Finset.range K, ∑ i ∈ box p, a k i ω *
            (w (tcell p k i) ω - clip p.lev (w (tcell p k i) ω))) ^ 2 ∂gI =
          (∑ k ∈ Finset.range K, ∑ i ∈ box p, ∫ ω, a k i ω ^ 2 ∂gI) *
            ∫ z, (z - clip p.lev z) ^ 2 ∂(gaussianReal 0 (Real.toNNReal (p.τ * p.h)))) :
    PL w f (fun _ => β) (fun _ => gI) (fun _ => F) (fun _ => id)
      (fun n => uu w (par Lp n) f β) := by
  intro t x ht
  have hE := fun n => sd_elem (F := F) (par Lp n) (par_ok Lp n).τ_pos (par_ok Lp n).h_pos
    (Finset.range ⌊(t : ℝ) / (par Lp n).τ⌋₊ ×ˢ box (par Lp n)) (sda w (par Lp n) f β t x)
    (sd_a_meas hw hF hf hβ (par_ok Lp n) t x) _
    (sd_a_bdd hf hfm hβ hL h0 h1 (par_ok Lp n) t x)
  choose E hE1 hE2 using hE
  refine ⟨E, fun _ => 0, tendsto_const_nhds, ?_, fun _ ε hε => ?_⟩
  · simp_rw [hE1]
    exact sd_noise hw C hf hfm hβ hL h0 h1 hmod t x ht
  · have hD := sd_drift hw C hf hfm hβ hL h0 h1 hb hmod t x ht
    have hR := sd_clip hw hf hfm hβ hL h0 h1 F hF horth t x
    have hs := ((hD.const_mul 2).add (hR.const_mul 2))
    simp only [mul_zero, add_zero] at hs
    filter_upwards [hs.eventually_le_const hε] with n hn
    rw [zero_add]
    refine le_trans ?_ hn
    obtain ⟨M, _, hM⟩ := sd_drift_bdd (w := w) hf hfm hβ hL h0 h1 hb t x
    have i1 := sd_powint (sd_drift_meas hw hf hβ (par_ok Lp n) t x) M (hM _ (par_ok Lp n)) 2
    have i2 := sd_clip_int hw hf hfm hβ hL h0 h1 hF (par_ok Lp n) t x
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2)
        (i2.const_mul 2)]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      ((i1.const_mul 2).add (i2.const_mul 2)) (ae_of_all _ fun ω => ?_)
    have e1 := uu_sum hw hf hfm hβ hL h0 h1 (par_ok Lp n) t x ω
    have e2 : uu w (par Lp n) f β t x ω - ha t f x - dr β (uu w (par Lp n) f β) t x ω -
        (E n).integral (fun A ω => w A (id ω)) ω = sdD w (par Lp n) f β t x ω -
          sdR w (par Lp n) f β t x ω := by
      rw [hE2, Finset.sum_product, e1, sdD, sdR]
      simp only [mul_sub, Finset.sum_sub_distrib, id]
      have : ∀ g : ℤ → ℝ, ∑ k ∈ Finset.range ⌊(t : ℝ) / (par Lp n).τ⌋₊, ∑ i ∈ box (par Lp n),
          ((1 / (par Lp n).h) * ∫ y in cell (par Lp n) i, heatKernel (t - k * (par Lp n).τ) (x -
              y) *
            sg (par Lp n).κ (st w (par Lp n) f β k y ω)) *
              clip (par Lp n).lev (w (tcell (par Lp n) k i) ω) =
          ∑ k ∈ Finset.range ⌊(t : ℝ) / (par Lp n).τ⌋₊, ∑ i ∈ box (par Lp n),
            sda w (par Lp n) f β t x k i ω * clip (par Lp n).lev (w (tcell (par Lp n) k i) ω) :=
        fun _ => Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun i _ => by
          rw [sda, ite_eq_left (Finset.mem_range.1 hk)]
      rw [this fun _ => 0]; ring
    simp only
    rw [e2]
    nlinarith [sq_nonneg (sdD w (par Lp n) f β t x ω + sdR w (par Lp n) f β t x ω)]
private theorem scheme {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ} (hw : IsWN w) (Cb : ℝ) : ∃ C : ℝ → ℝ,
    ∀ (f : ℝ → ℝ), Continuous f → (∀ x, f x ∈ Icc (0 : ℝ) 1) → ∀ (β : ℝ → ℝ) (Lp : ℝ),
        Continuous β →
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) → 0 ≤ β 0 → β 1 ≤ 0 →
      (∀ z ∈ Icc (0 : ℝ) 1, |β z| ≤ Cb) →
      ∃ (r : ℕ → ℝ) (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → ℝ)))
        (u : ℕ → ℝ≥0 → ℝ → (ℕ → ℝ) → ℝ), Tendsto r atTop (𝓝 0) ∧ (∀ n, 0 ≤ r n) ∧
        (∀ n, Apx w f C (r n) gI F id (u n)) ∧
        PL w f (fun _ => β) (fun _ => gI) (fun _ => F) (fun _ => id) u := by
  obtain ⟨C, hC⟩ := scheme_mod hw Cb
  obtain ⟨F, hF, hFo⟩ := exists_filtration hw
  refine ⟨C, fun f hf hfm β Lp hβ hL h0 h1 hb => ⟨fun n => Real.sqrt (par Lp n).τ, F,
    fun n => uu w (par Lp n) f β, by simpa using (sd_tau_lim Lp).sqrt, fun n => Real.sqrt_nonneg _,
    fun n => ?_, ?_⟩⟩
  · have hp := par_ok Lp n
    exact ⟨sd_prob, measurable_id, Measure.map_id, hF, uu_meas hw hf hβ hp,
        uu_adapted hw hF hf hβ hp,
      uu_mem hf hfm hβ hL h0 h1 hp, uu_zero hp, hC f hf hfm β Lp hβ hL h0 h1 hb _ hp⟩
  · exact scheme_pl hw C hf hfm hβ hL h0 h1 hb
      (fun n => hC f hf hfm β Lp hβ hL h0 h1 hb _ (par_ok Lp n)) F hF
      (fun p Lp hp K a ha hA => (hFo p Lp hp K a ha hA).2)
end SD

/-! ### Stable compactness -/

private lemma stb_int {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {Y : Type*} [MeasurableSpace Y] {γ : Measure Y} {μ : Measure (X × Y)}
    (hs : μ.map Prod.snd = γ) {Φ : X → ℝ} (hΦ : Continuous Φ) {K : ℝ} (hK : ∀ d, |Φ d| ≤ K)
    {Ψ : Y → ℝ} (hΨ : Integrable Ψ γ) : Integrable (fun p => Φ p.1 * Ψ p.2) μ := by
  subst hs
  exact (hΨ.comp_measurable measurable_snd).bdd_mul
    (hΦ.measurable.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun p => hK p.1)

private lemma stb_approx {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {Y : Type*} [MeasurableSpace Y] {γ : Measure Y} {μ : Measure (X × Y)}
    (hs : μ.map Prod.snd = γ) {Φ : X → ℝ} (hΦ : Continuous Φ) {K : ℝ} (hK : ∀ d, |Φ d| ≤ K)
    {Ψ g : Y → ℝ} (hΨ : Integrable Ψ γ) (hg : Integrable g γ) :
    |∫ p, Φ p.1 * Ψ p.2 ∂μ - ∫ p, Φ p.1 * g p.2 ∂μ| ≤ K * ∫ y, ‖Ψ y - g y‖ ∂γ := by
  rw [← integral_sub (stb_int hs hΦ hK hΨ) (stb_int hs hΦ hK hg)]
  have hd : Integrable (fun y => ‖Ψ y - g y‖) γ := (hΨ.sub hg).norm
  have hm : ∫ y, ‖Ψ y - g y‖ ∂γ = ∫ p, ‖Ψ p.2 - g p.2‖ ∂μ := by
    subst hs
    exact integral_map measurable_snd.aemeasurable hd.aestronglyMeasurable
  have hd' : Integrable (fun p : X × Y => ‖Ψ p.2 - g p.2‖) μ := by
    subst hs
    exact hd.comp_measurable measurable_snd
  rw [hm, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hd'.const_mul K) (ae_of_all _ fun p => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)

private lemma stb_tight {Q : Type} [Countable Q] (μ : ℕ → Measure ((Q → ℝ) × (ℕ → ℝ)))
    {γ : Measure (ℕ → ℝ)} [IsProbabilityMeasure γ]
    (hs : ∀ n, (μ n).map Prod.snd = γ) (hb : ∀ n, ∀ᵐ p ∂(μ n), ∀ q, |p.1 q| ≤ 1) :
    IsTightMeasureSet (range μ) := by
  have hγ : IsTightMeasureSet {γ} := isTightMeasureSet_singleton
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hγ ⊢
  intro ε hε
  obtain ⟨K, hK, hKε⟩ := hγ ε hε
  refine ⟨(Set.pi univ fun _ => Icc (-1) 1) ×ˢ K,
    (isCompact_univ_pi fun _ => isCompact_Icc).prod hK, ?_⟩
  rintro _ ⟨n, rfl⟩
  refine le_trans (measure_mono_ae ?_) ((Measure.map_apply measurable_snd
    hK.measurableSet.compl).symm.trans_le ((hs n).symm ▸ hKε γ rfl))
  filter_upwards [hb n] with p hp hpc hpK
  exact hpc ⟨fun q _ => abs_le.1 (hp q), hpK⟩

private lemma stb_gI : IsProbabilityMeasure gI := by
  unfold gI
  infer_instance

private theorem stable {Q : Type} [Countable Q] (μ : ℕ → Measure ((Q → ℝ) × (ℕ → ℝ)))
    (hp : ∀ n, IsProbabilityMeasure (μ n)) (hs : ∀ n, (μ n).map Prod.snd = gI)
    (hb : ∀ n, ∀ᵐ p ∂(μ n), ∀ q, |p.1 q| ≤ 1) :
    ∃ (φ : ℕ → ℕ) (ν : Measure ((Q → ℝ) × (ℕ → ℝ))), StrictMono φ ∧ IsProbabilityMeasure ν ∧
      ν.map Prod.snd = gI ∧ (∀ᵐ p ∂ν, ∀ q, |p.1 q| ≤ 1) ∧
      ∀ (Φ : (Q → ℝ) → ℝ) (Ψ : (ℕ → ℝ) → ℝ), Continuous Φ → (∃ K, ∀ d, |Φ d| ≤ K) →
        Measurable Ψ → Integrable Ψ gI →
        Tendsto (fun n => ∫ p, Φ p.1 * Ψ p.2 ∂(μ (φ n))) atTop (𝓝 (∫ p, Φ p.1 * Ψ p.2 ∂ν)) := by
  have hgI := stb_gI
  let m : ℕ → ProbabilityMeasure ((Q → ℝ) × (ℕ → ℝ)) := fun n => ⟨μ n, hp n⟩
  have hc : IsCompact (closure (range m)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    convert stb_tight μ hs hb using 1
    ext ρ
    exact ⟨fun ⟨_, ⟨n, hn⟩, h⟩ => ⟨n, by rw [← h, ← hn]; rfl⟩, fun ⟨n, hn⟩ => ⟨m n, ⟨n, rfl⟩, hn⟩⟩
  obtain ⟨ν, -, φ, hφ, hν⟩ := hc.tendsto_subseq fun n => subset_closure (mem_range_self n)
  have hν2 : (ν : Measure ((Q → ℝ) × (ℕ → ℝ))).map Prod.snd = gI := by
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν
      (continuous_snd (X := Q → ℝ) (Y := ℕ → ℝ))
    let G : ProbabilityMeasure (ℕ → ℝ) := ⟨gI, hgI⟩
    have h2 : ∀ n, ((m ∘ φ) n).map (Prod.snd : (Q → ℝ) × (ℕ → ℝ) → ℕ → ℝ) = G :=
      fun n => Subtype.ext (hs (φ n))
    simp_rw [h2] at h1
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h1 tendsto_const_nhds)
  have hνp : IsProbabilityMeasure (ν : Measure ((Q → ℝ) × (ℕ → ℝ))) := inferInstance
  refine ⟨φ, ν, hφ, hνp, hν2, ?_, ?_⟩
  · have hF : IsClosed {p : (Q → ℝ) × (ℕ → ℝ) | ∀ q, |p.1 q| ≤ 1} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun q => isClosed_le (by fun_prop) continuous_const
    have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν hF
    have h2 : ∀ n, (((m ∘ φ) n : ProbabilityMeasure _) : Measure ((Q → ℝ) × (ℕ → ℝ)))
        {p : (Q → ℝ) × (ℕ → ℝ) | ∀ q, |p.1 q| ≤ 1} = 1 := fun n =>
      (@prob_compl_eq_zero_iff _ _ _ _ (hp (φ n)) hF.measurableSet).1 (mem_ae_iff.1 (hb (φ n)))
    simp_rw [h2, limsup_const] at h1
    exact mem_ae_iff.2 <| (prob_compl_eq_zero_iff hF.measurableSet).2 (le_antisymm prob_le_one h1)
  · rintro Φ Ψ hΦ ⟨K, hK⟩ - hΨ
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨g, hg, hgi⟩ := hΨ.exists_boundedContinuous_integral_sub_le
      (ε := ε / (3 * (K + 1))) (by positivity)
    have hKε : K * ∫ y, ‖Ψ y - g y‖ ∂gI < ε / 3 := by
      calc K * ∫ y, ‖Ψ y - g y‖ ∂gI ≤ K * (ε / (3 * (K + 1))) :=
            mul_le_mul_of_nonneg_left hg hK0
        _ < (K + 1) * (ε / (3 * (K + 1))) := by
            have : 0 < ε / (3 * (K + 1)) := by positivity
            nlinarith
        _ = ε / 3 := by field_simp
    let h : BoundedContinuousFunction ((Q → ℝ) × (ℕ → ℝ)) ℝ :=
      (BoundedContinuousFunction.ofNormedAddCommGroup Φ hΦ K hK).compContinuous
        ⟨Prod.fst, continuous_fst⟩ * g.compContinuous ⟨Prod.snd, continuous_snd⟩
    have hh := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν) h
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hh) (ε / 3) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have a1 := (stb_approx (hs (φ n)) hΦ hK hΨ hgi).trans_lt hKε
    have a2 := (stb_approx hν2 hΦ hK hΨ hgi).trans_lt hKε
    have a3 : |∫ p, Φ p.1 * g p.2 ∂(μ (φ n)) -
        ∫ p, Φ p.1 * g p.2 ∂(ν : Measure ((Q → ℝ) × (ℕ → ℝ)))| < ε / 3 := hN n hn
    rw [Real.dist_eq]
    rw [abs_lt] at *
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-! ### Continuous modification -/

/-- The grid point `(i / 2 ^ n, j / 2 ^ n)`. -/
private def kolPt (n i : ℕ) (j : ℤ) : ℚ≥0 × ℚ := ((i : ℚ≥0) / 2 ^ n, (j : ℚ) / 2 ^ n)

/-- The lower left grid point of level `n` next to `p`. -/
private noncomputable def kolG (n : ℕ) (p : ℝ≥0 × ℝ) : ℚ≥0 × ℚ :=
  kolPt n ⌊2 ^ n * (p.1 : ℝ)⌋₊ ⌊2 ^ n * p.2⌋

/-- Borel–Cantelli with a geometric rate. -/
private lemma kol_bc {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Integrable (X n) P) (h0 : ∀ n ω, 0 ≤ X n ω) (c : ℝ)
    (hc : ∀ n, ∫ ω, X n ω ∂P ≤ c * (1 / 4) ^ n) :
    ∀ᵐ ω ∂P, ∃ K : ℝ, 1 ≤ K ∧ ∀ n, X n ω ≤ (K * (19 / 20) ^ n) ^ 16 := by
  have hc0 : 0 ≤ c := by
    have := (integral_nonneg (h0 0)).trans (hc 0)
    simpa using this
  have hm : ∀ n, AEMeasurable (fun ω => ENNReal.ofReal ((((20 / 19 : ℝ) ^ 16) ^ n) * X n ω)) P :=
    fun n => ((hX n).aemeasurable.const_mul _).ennreal_ofReal
  have hf : ∫⁻ ω, ∑' n, ENNReal.ofReal ((((20 / 19 : ℝ) ^ 16) ^ n) * X n ω) ∂P ≠ ∞ := by
    rw [lintegral_tsum hm]
    have hs' : Summable fun n : ℕ => c * (3 / 5 : ℝ) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left c
    refine ne_top_of_le_ne_top hs'.tsum_ofReal_ne_top (tsum_le_tsum fun n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal ((hX n).const_mul _)
      (ae_of_all _ fun ω => mul_nonneg (by positivity) (h0 n ω)), integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ((20 / 19 : ℝ) ^ 16) ^ n * ∫ ω, X n ω ∂P
        ≤ ((20 / 19 : ℝ) ^ 16) ^ n * (c * (1 / 4) ^ n) :=
          mul_le_mul_of_nonneg_left (hc n) (by positivity)
      _ = c * ((20 / 19 : ℝ) ^ 16 * (1 / 4)) ^ n := by rw [mul_pow]; ring
      _ ≤ c * (3 / 5) ^ n := by gcongr; norm_num
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hf] with ω hω
  set S := ∑' n, ENNReal.ofReal ((((20 / 19 : ℝ) ^ 16) ^ n) * X n ω) with hS
  refine ⟨max 1 S.toReal, le_max_left _ _, fun n => ?_⟩
  have h1 : ((20 / 19 : ℝ) ^ 16) ^ n * X n ω ≤ S.toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hω.ne]
    exact le_tsum (fun n => ENNReal.ofReal ((((20 / 19 : ℝ) ^ 16) ^ n) * X n ω)) n
  have h2 : ((20 / 19 : ℝ) ^ 16) ^ n * X n ω ≤ (max 1 S.toReal) ^ 16 :=
    (h1.trans (le_max_right _ _)).trans (le_self_pow₀ (le_max_left _ _) (by norm_num))
  have h3 : X n ω = ((19 / 20 : ℝ) ^ n) ^ 16 * (((20 / 19 : ℝ) ^ 16) ^ n * X n ω) := by
    rw [← mul_assoc, ← pow_mul, mul_comm n 16, pow_mul, ← mul_pow]
    norm_num
  rw [h3, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

private lemma kol_two (n i : ℕ) (j : ℤ) : kolPt n i j = kolPt (n + 1) (2 * i) (2 * j) := by
  refine Prod.ext ?_ ?_ <;> simp only [kolPt] <;> push_cast <;>
    rw [pow_succ, mul_comm (2 : _) (_ : _), mul_div_mul_right _ _ two_ne_zero]

private lemma kol_fl {y : ℝ} (hy : 0 ≤ y) : ∃ a < 2, ⌊2 * y⌋₊ = 2 * ⌊y⌋₊ + a := by
  have h1 := Nat.floor_le hy
  have h2 := Nat.lt_floor_add_one y
  have h3 := Nat.floor_le (show 0 ≤ 2 * y by linarith)
  have h4 := Nat.lt_floor_add_one (2 * y)
  have h5 : ((2 * ⌊y⌋₊ : ℕ) : ℝ) < (⌊2 * y⌋₊ + 1 : ℕ) := by push_cast; linarith
  have h6 : ((⌊2 * y⌋₊ : ℕ) : ℝ) < (2 * ⌊y⌋₊ + 2 : ℕ) := by push_cast; linarith
  rw [Nat.cast_lt] at h5 h6
  exact ⟨⌊2 * y⌋₊ - 2 * ⌊y⌋₊, by omega, by omega⟩

private lemma kol_fz (y : ℝ) : ∃ b : ℕ, b < 2 ∧ ⌊2 * y⌋ = 2 * ⌊y⌋ + b := by
  have h1 := Int.floor_le y
  have h2 := Int.lt_floor_add_one y
  have h3 := Int.floor_le (2 * y)
  have h4 := Int.lt_floor_add_one (2 * y)
  have h5 : ((2 * ⌊y⌋ : ℤ) : ℝ) < (⌊2 * y⌋ + 1 : ℤ) := by push_cast; linarith
  have h6 : ((⌊2 * y⌋ : ℤ) : ℝ) < (2 * ⌊y⌋ + 2 : ℤ) := by push_cast; linarith
  rw [Int.cast_lt] at h5 h6
  exact ⟨(⌊2 * y⌋ - 2 * ⌊y⌋).toNat, by omega, by omega⟩

private lemma kol_box {p : ℝ≥0 × ℝ} {m : ℕ} (h1 : (p.1 : ℝ) ≤ m) (h2 : |p.2| ≤ m) (n : ℕ) :
    ⌊2 ^ n * (p.1 : ℝ)⌋₊ ≤ m * 2 ^ n ∧ |⌊2 ^ n * p.2⌋| ≤ m * 2 ^ n := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [abs_le] at h2
  constructor
  · refine Nat.floor_le_of_le ?_
    push_cast
    nlinarith
  · refine abs_le.2 ⟨Int.le_floor.2 ?_, ?_⟩
    · push_cast
      nlinarith
    · have h : ((⌊2 ^ n * p.2⌋ : ℤ) : ℝ) ≤ ((m * 2 ^ n : ℤ) : ℝ) := by
        push_cast
        nlinarith [Int.floor_le (2 ^ n * p.2)]
      exact_mod_cast h

/-- The increments of `e` along the grid of level `n` in the box of size `m`. -/
private def kolInc (e : ℚ≥0 × ℚ → ℝ) (m : ℕ) (K : ℝ) : Prop :=
  ∀ n i : ℕ, ∀ j : ℤ, i ≤ m * 2 ^ n → |j| ≤ m * 2 ^ n → ∀ a b : ℕ, a < 2 → b < 2 →
    |e (kolPt n (i + a) (j + b)) - e (kolPt n i j)| ≤ K * (19 / 20) ^ n

private lemma kol_step {e : ℚ≥0 × ℚ → ℝ} {m : ℕ} {K : ℝ} (hK : 0 ≤ K) (h : kolInc e m K)
    {p : ℝ≥0 × ℝ} (h1 : (p.1 : ℝ) ≤ m) (h2 : |p.2| ≤ m) (n : ℕ) :
    dist (e (kolG n p)) (e (kolG (n + 1) p)) ≤ K * (19 / 20) ^ n := by
  obtain ⟨a, ha, ha'⟩ := kol_fl (show 0 ≤ 2 ^ n * (p.1 : ℝ) by positivity)
  obtain ⟨b, hb, hb'⟩ := kol_fz (2 ^ n * p.2)
  obtain ⟨b1, b2⟩ := kol_box h1 h2 n
  have h3 := h (n + 1) (2 * ⌊2 ^ n * (p.1 : ℝ)⌋₊) (2 * ⌊2 ^ n * p.2⌋)
    (by rw [pow_succ]; linarith) (by rw [abs_mul, abs_two, pow_succ]; linarith) a b ha hb
  rw [← kol_two, ← ha', ← hb', ← mul_assoc, ← mul_assoc, ← pow_succ'] at h3
  rw [dist_comm, Real.dist_eq]
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ hK)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ

private lemma kol_near {e : ℚ≥0 × ℚ → ℝ} {m : ℕ} {K : ℝ} (h : kolInc e m K)
    {p p' : ℝ≥0 × ℝ} (h1 : (p.1 : ℝ) ≤ m) (h2 : |p.2| ≤ m) (h1' : (p'.1 : ℝ) ≤ m)
    (h2' : |p'.2| ≤ m) (n : ℕ) (hp : dist p p' < (1 / 2) ^ n) :
    |e (kolG n p) - e (kolG n p')| ≤ 2 * (K * (19 / 20) ^ n) := by
  obtain ⟨b1, b2⟩ := kol_box h1 h2 n
  obtain ⟨b1', b2'⟩ := kol_box h1' h2' n
  have hp0 : (0 : ℝ) < 2 ^ n := by positivity
  have hpp : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [Prod.dist_eq, max_lt_iff, NNReal.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hp
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := hp
  unfold kolG
  have u1 := Nat.floor_le (show 0 ≤ 2 ^ n * (p.1 : ℝ) by positivity)
  have u2 := Nat.lt_floor_add_one (2 ^ n * (p.1 : ℝ))
  have u3 := Nat.floor_le (show 0 ≤ 2 ^ n * (p'.1 : ℝ) by positivity)
  have u4 := Nat.lt_floor_add_one (2 ^ n * (p'.1 : ℝ))
  have v1 := Int.floor_le (2 ^ n * p.2)
  have v2 := Int.lt_floor_add_one (2 ^ n * p.2)
  have v3 := Int.floor_le (2 ^ n * p'.2)
  have v4 := Int.lt_floor_add_one (2 ^ n * p'.2)
  generalize ⌊2 ^ n * (p.1 : ℝ)⌋₊ = i at *
  generalize ⌊2 ^ n * (p'.1 : ℝ)⌋₊ = i' at *
  generalize ⌊2 ^ n * p.2⌋ = j at *
  generalize ⌊2 ^ n * p'.2⌋ = j' at *
  have w1 : (i : ℝ) < (i' + 2 : ℕ) := by push_cast; nlinarith
  have w2 : (i' : ℝ) < (i + 2 : ℕ) := by push_cast; nlinarith
  have w3 : (j : ℝ) < (j' + 2 : ℤ) := by push_cast; nlinarith
  have w4 : (j' : ℝ) < (j + 2 : ℤ) := by push_cast; nlinarith
  rw [Nat.cast_lt] at w1 w2
  rw [Int.cast_lt] at w3 w4
  have hj : |min j j'| ≤ m * 2 ^ n := by
    rcases min_choice j j' with h | h <;> rw [h] <;> assumption
  have k1 := h n (min i i') (min j j') (by omega) hj (i - min i i') (j - min j j').toNat
    (by omega) (by omega)
  have k2 := h n (min i i') (min j j') (by omega) hj (i' - min i i') (j' - min j j').toNat
    (by omega) (by omega)
  rw [show min i i' + (i - min i i') = i by omega,
    show min j j' + ((j - min j j').toNat : ℤ) = j by omega] at k1
  rw [show min i i' + (i' - min i i') = i' by omega,
    show min j j' + ((j' - min j j').toNat : ℤ) = j' by omega] at k2
  rw [abs_le] at *
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

/-- The deterministic part: small grid increments give a continuous limit. -/
private lemma kol_det {e : ℚ≥0 × ℚ → ℝ} (h : ∀ m : ℕ, ∃ K, 1 ≤ K ∧ kolInc e m K) :
    ∃ F : ℝ≥0 × ℝ → ℝ, Continuous F ∧
      ∀ p, Tendsto (fun n => e (kolG n p)) atTop (𝓝 (F p)) := by
  choose K hK hi using h
  have hex : ∀ p : ℝ≥0 × ℝ, ∃ m : ℕ, (p.1 : ℝ) < m ∧ |p.2| < m := fun p => by
    obtain ⟨m, hm⟩ := exists_nat_gt (max (p.1 : ℝ) |p.2|)
    exact ⟨m, (le_max_left _ _).trans_lt hm, (le_max_right _ _).trans_lt hm⟩
  have hc : ∀ p, ∃ a, Tendsto (fun n => e (kolG n p)) atTop (𝓝 a) := fun p => by
    obtain ⟨m, h1, h2⟩ := hex p
    exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (19 / 20) (K m) (by norm_num)
      (kol_step (by linarith [hK m]) (hi m) h1.le h2.le))
  choose F hF using hc
  refine ⟨F, continuous_iff_continuousAt.2 fun p => ?_, hF⟩
  obtain ⟨m, h1, h2⟩ := hex p
  have hd : ∀ q : ℝ≥0 × ℝ, (q.1 : ℝ) ≤ m → |q.2| ≤ m → ∀ n,
      dist (e (kolG n q)) (F q) ≤ 20 * (K m * (19 / 20) ^ n) := fun q h1 h2 n => by
    have := dist_le_of_le_geometric_of_tendsto (19 / 20) (K m) (by norm_num)
      (kol_step (by linarith [hK m]) (hi m) h1 h2) (hF q) n
    refine this.trans (le_of_eq ?_)
    ring
  rw [Metric.continuousAt_iff']
  intro ε hε
  have ht : Tendsto (fun n : ℕ => 42 * (K m * (19 / 20 : ℝ) ^ n)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (19 / 20 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (K m)).const_mul 42
    simpa using this
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  have c1 : ∀ᶠ q : ℝ≥0 × ℝ in 𝓝 p, (q.1 : ℝ) < m :=
    (NNReal.continuous_coe.comp continuous_fst).continuousAt.eventually (gt_mem_nhds h1)
  have c2 : ∀ᶠ q : ℝ≥0 × ℝ in 𝓝 p, |q.2| < m :=
    (continuous_abs.comp continuous_snd).continuousAt.eventually (gt_mem_nhds h2)
  filter_upwards [c1, c2, Metric.ball_mem_nhds p (ε := (1 / 2) ^ n) (by positivity)]
    with q q1 q2 q3
  have e1 := hd q q1.le q2.le n
  have e2 := hd p h1.le h2.le n
  have e3 := kol_near (hi m) q1.le q2.le h1.le h2.le n q3
  rw [Real.dist_eq] at *
  rw [abs_le] at e1 e2 e3
  refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) hn <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

private lemma kol_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℚ≥0 × ℚ → Ω → ℝ} {C : ℝ → ℝ}
    (hm : ∀ (T : ℝ) (q q' : ℚ≥0 × ℚ), (q.1 : ℝ) ≤ T → (q'.1 : ℝ) ≤ T →
      ∫ ω, (d q ω - d q' ω) ^ 16 ∂P ≤
        C T * (Real.sqrt |(q.1 : ℝ) - q'.1| + |(q.2 : ℝ) - q'.2|) ^ 8)
    (T : ℝ) (q q' : ℚ≥0 × ℚ) (h1 : (q.1 : ℝ) ≤ T) (h2 : (q'.1 : ℝ) ≤ T) (n : ℕ)
    (h3 : |(q.1 : ℝ) - q'.1| ≤ (1 / 2) ^ n) (h4 : |(q.2 : ℝ) - q'.2| ≤ (1 / 2) ^ n) :
    ∫ ω, (d q ω - d q' ω) ^ 16 ∂P ≤ |C T| * 256 * (1 / 16) ^ n := by
  have hs : Real.sqrt ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 2) ^ n := Real.sq_sqrt (by positivity)
  have h5 : (1 / 2 : ℝ) ^ n ≤ Real.sqrt ((1 / 2 : ℝ) ^ n) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have h6 : Real.sqrt |(q.1 : ℝ) - q'.1| + |(q.2 : ℝ) - q'.2| ≤ 2 * Real.sqrt ((1 / 2) ^ n) := by
    linarith [Real.sqrt_le_sqrt h3]
  calc _ ≤ C T * (Real.sqrt |(q.1 : ℝ) - q'.1| + |(q.2 : ℝ) - q'.2|) ^ 8 := hm T q q' h1 h2
    _ ≤ |C T| * (2 * Real.sqrt ((1 / 2) ^ n)) ^ 8 := by
      gcongr
      exact le_abs_self _
    _ = |C T| * 256 * (Real.sqrt ((1 / 2) ^ n) ^ 2) ^ 4 := by ring
    _ = _ := by rw [hs, ← pow_mul, mul_comm n 4, pow_mul]; norm_num

private lemma kol_int {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℚ≥0 × ℚ → Ω → ℝ} (hd : ∀ q, Measurable (d q)) (hb : ∀ᵐ ω ∂P, ∀ q, |d q ω| ≤ 1)
    (q q' : ℚ≥0 × ℚ) : Integrable (fun ω => (d q ω - d q' ω) ^ 16) P := by
  refine Integrable.of_bound (((hd q).sub (hd q')).pow_const 16).aestronglyMeasurable (2 ^ 16) ?_
  filter_upwards [hb] with ω h
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 16
  linarith [abs_sub (d q ω) (d q' ω), h q, h q']

private lemma kol_inc_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℚ≥0 × ℚ → Ω → ℝ} (hd : ∀ q, Measurable (d q)) (hb : ∀ᵐ ω ∂P, ∀ q, |d q ω| ≤ 1)
    {C : ℝ → ℝ} (hm : ∀ (T : ℝ) (q q' : ℚ≥0 × ℚ), (q.1 : ℝ) ≤ T → (q'.1 : ℝ) ≤ T →
      ∫ ω, (d q ω - d q' ω) ^ 16 ∂P ≤
        C T * (Real.sqrt |(q.1 : ℝ) - q'.1| + |(q.2 : ℝ) - q'.2|) ^ 8) (m : ℕ) :
    ∀ᵐ ω ∂P, ∃ K, 1 ≤ K ∧ kolInc (fun q => d q ω) m K := by
  let W : ℕ → Finset (ℕ × ℤ × ℕ × ℕ) := fun n => Finset.range (m * 2 ^ n + 1) ×ˢ
    Finset.Icc (-(m * 2 ^ n : ℤ)) (m * 2 ^ n) ×ˢ Finset.range 2 ×ˢ Finset.range 2
  let Y : ℕ → ℕ × ℤ × ℕ × ℕ → Ω → ℝ := fun n k ω =>
    (d (kolPt n (k.1 + k.2.2.1) (k.2.1 + k.2.2.2)) ω - d (kolPt n k.1 k.2.1) ω) ^ 16
  have hY : ∀ n k, Integrable (Y n k) P := fun n k => kol_int hd hb _ _
  have hY0 : ∀ n k ω, 0 ≤ Y n k ω := fun n k ω => Even.pow_nonneg (by decide) _
  have hcard : ∀ n, ((W n).card : ℝ) ≤ (m + 1) * (2 * m + 1) * 4 * 4 ^ n := fun n => by
    have h1 : (W n).card = (m * 2 ^ n + 1) * ((2 * (m * 2 ^ n) + 1) * 4) := by
      simp only [W, Finset.card_product, Finset.card_range, Int.card_Icc]
      congr 2
      have : (m * 2 ^ n : ℤ) = ((m * 2 ^ n : ℕ) : ℤ) := by push_cast; rfl
      rw [this]
      omega
    have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have h3 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    rw [h1, h3]
    push_cast
    calc ((m : ℝ) * 2 ^ n + 1) * ((2 * (m * 2 ^ n) + 1) * 4)
        ≤ (m * 2 ^ n + 2 ^ n) * ((2 * (m * 2 ^ n) + 2 ^ n) * 4) := by gcongr
      _ = _ := by ring
  have hbd : ∀ n, ∀ k ∈ W n, ∫ ω, Y n k ω ∂P ≤ |C (m + 1)| * 256 * (1 / 16) ^ n := by
    rintro n ⟨i, j, a, b⟩ hk
    simp only [W, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hk
    obtain ⟨k1, -, k3, k4⟩ := hk
    have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have k1' : (i : ℝ) ≤ m * 2 ^ n := by exact_mod_cast Nat.lt_succ_iff.1 k1
    have k3' : (a : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 k3
    have k4' : (b : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 k4
    refine kol_moment hm (m + 1) _ _ ?_ ?_ n ?_ ?_
    · simp only [kolPt]
      push_cast
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    · simp only [kolPt]
      push_cast
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    · simp only [kolPt]
      push_cast
      rw [← sub_div, add_sub_cancel_left, abs_of_nonneg (by positivity), one_div_pow]
      gcongr
    · simp only [kolPt]
      push_cast
      rw [← sub_div, add_sub_cancel_left, abs_of_nonneg (by positivity), one_div_pow]
      gcongr
  have hX := kol_bc (P := P) (X := fun n ω => ∑ k ∈ W n, Y n k ω)
    (fun n => integrable_finsetSum _ fun k _ => hY n k)
    (fun n ω => Finset.sum_nonneg fun k _ => hY0 n k ω)
    ((m + 1) * (2 * m + 1) * 4 * (|C (m + 1)| * 256)) (fun n => by
      rw [integral_finsetSum _ fun k _ => hY n k]
      refine (Finset.sum_le_card_nsmul _ _ _ (hbd n)).trans ?_
      rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (hcard n) (by positivity)).trans (le_of_eq ?_)
      have : (1 / 4 : ℝ) ^ n = 4 ^ n * (1 / 16) ^ n := by rw [← mul_pow]; norm_num
      rw [this]
      ring)
  filter_upwards [hX] with ω ⟨K, hK, h⟩
  refine ⟨K, hK, fun n i j hi hj a b ha hb => ?_⟩
  have hmem : (i, j, a, b) ∈ W n := by
    simp only [W, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    exact ⟨Nat.lt_succ_of_le hi, abs_le.1 hj, ha, hb⟩
  have h1 := (Finset.single_le_sum (f := fun k => Y n k ω) (fun k _ => hY0 n k ω) hmem).trans (h n)
  refine (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (n := 16) (by norm_num)).1 ?_
  rw [← abs_pow, abs_of_nonneg (hY0 n (i, j, a, b) ω)]
  exact h1

private lemma kol_rat {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℚ≥0 × ℚ → Ω → ℝ} (hd : ∀ q, Measurable (d q)) (hb : ∀ᵐ ω ∂P, ∀ q, |d q ω| ≤ 1)
    {C : ℝ → ℝ} (hm : ∀ (T : ℝ) (q q' : ℚ≥0 × ℚ), (q.1 : ℝ) ≤ T → (q'.1 : ℝ) ≤ T →
      ∫ ω, (d q ω - d q' ω) ^ 16 ∂P ≤
        C T * (Real.sqrt |(q.1 : ℝ) - q'.1| + |(q.2 : ℝ) - q'.2|) ^ 8) (q : ℚ≥0 × ℚ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => d (kolG n ((q.1 : ℝ≥0), (q.2 : ℝ))) ω) atTop (𝓝 (d q ω)) := by
  have hX := kol_bc (P := P)
    (X := fun n ω => (d (kolG n ((q.1 : ℝ≥0), (q.2 : ℝ))) ω - d q ω) ^ 16)
    (fun n => kol_int hd hb _ _) (fun n ω => Even.pow_nonneg (by decide) _)
    (|C q.1| * 256) (fun n => by
      have hp : (0 : ℝ) < 2 ^ n := by positivity
      have hq : ((q.1 : ℝ≥0) : ℝ) = q.1 := by norm_cast
      have u1 := Nat.floor_le (show 0 ≤ 2 ^ n * (q.1 : ℝ) by positivity)
      have u2 := Nat.lt_floor_add_one (2 ^ n * (q.1 : ℝ))
      have v1 := Int.floor_le (2 ^ n * (q.2 : ℝ))
      have v2 := Int.lt_floor_add_one (2 ^ n * (q.2 : ℝ))
      have hk : (⌊2 ^ n * (q.1 : ℝ)⌋₊ : ℝ) / 2 ^ n ≤ q.1 := by
        rw [div_le_iff₀ hp]
        linarith
      refine (kol_moment hm q.1 _ q ?_ le_rfl n ?_ ?_).trans ?_
      · simp only [kolG, kolPt, hq]
        push_cast
        exact hk
      · simp only [kolG, kolPt, hq]
        push_cast
        rw [abs_sub_comm, abs_of_nonneg (by linarith), one_div_pow, sub_le_iff_le_add, ← add_div,
          le_div_iff₀ hp]
        linarith
      · simp only [kolG, kolPt]
        push_cast
        have : (⌊2 ^ n * (q.2 : ℝ)⌋ : ℝ) / 2 ^ n ≤ q.2 := by
          rw [div_le_iff₀ hp]
          linarith
        rw [abs_sub_comm, abs_of_nonneg (by linarith), one_div_pow, sub_le_iff_le_add, ← add_div,
          le_div_iff₀ hp]
        linarith
      · gcongr
        norm_num)
  filter_upwards [hX] with ω ⟨K, hK, h⟩
  have ht : Tendsto (fun n : ℕ => K * (19 / 20 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (19 / 20 : ℝ)) (by norm_num)
      (by norm_num)).const_mul K
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ht)
  rw [Real.dist_eq]
  refine (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (n := 16) (by norm_num)).1 ?_
  rw [← abs_pow, abs_of_nonneg (Even.pow_nonneg (by decide) _)]
  exact h n

private theorem kol {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d : ℚ≥0 × ℚ → Ω → ℝ) (hd : ∀ q, Measurable (d q)) (hb : ∀ᵐ ω ∂P, ∀ q, |d q ω| ≤ 1) (C : ℝ → ℝ)
    (hm : ∀ (T : ℝ) (q q' : ℚ≥0 × ℚ), (q.1 : ℝ) ≤ T → (q'.1 : ℝ) ≤ T →
      ∫ ω, (d q ω - d q' ω) ^ 16 ∂P ≤
        C T * (Real.sqrt |(q.1 : ℝ) - q'.1| + |(q.2 : ℝ) - q'.2|) ^ 8) :
    ∃ D : ℝ≥0 → ℝ → Ω → ℝ, (∀ ω, Continuous fun p : ℝ≥0 × ℝ => D p.1 p.2 ω) ∧
      (∀ t x, Measurable (D t x)) ∧ ∀ q : ℚ≥0 × ℚ, D (q.1 : ℝ≥0) (q.2 : ℝ) =ᵐ[P] d q := by
  classical
  have hg := ae_all_iff.2 (kol_inc_ae hd hb hm)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hg)
  have hgood : ∀ ω ∉ N, ∀ m : ℕ, ∃ K, 1 ≤ K ∧ kolInc (fun q => d q ω) m K := fun ω hω => by
    by_contra h
    exact hω (hN h)
  choose F hF hFt using fun (ω : Ω) (hω : ω ∉ N) => kol_det (hgood ω hω)
  refine ⟨fun t x ω => if hω : ω ∉ N then F ω hω (t, x) else 0, fun ω => ?_, fun t x => ?_,
    fun q => ?_⟩
  · by_cases hω : ω ∉ N
    · simpa only [dite_eq_left hω] using hF ω hω
    · simpa only [dite_eq_right hω] using continuous_const
  · refine measurable_of_tendsto_metrizable
      (f := fun n => Nᶜ.indicator (d (kolG n (t, x)))) (fun n => (hd _).indicator hNm.compl)
      (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∉ N
    · simpa only [dite_eq_left hω, indicator_of_mem (show ω ∈ Nᶜ from hω)] using hFt ω hω (t, x)
    · simpa only [dite_eq_right hω, indicator_of_notMem (show ω ∉ Nᶜ from hω)] using
        tendsto_const_nhds
  · filter_upwards [kol_rat hd hb hm q, measure_eq_zero_iff_ae_notMem.1 hN0] with ω h1 h2
    simp only [dite_eq_left h2]
    exact tendsto_nhds_unique (hFt ω h2 _) h1

/-! ### Uniform discretisation -/

/-- cells of a grid covering the box `(0,T] × (-M,M]` with mesh `h` -/
private structure DisG (T : ℝ≥0) (M h : ℝ) {N : ℕ} (a : Fin N → ℝ≥0) (b : Fin N → ℝ)
    (s' : Fin N → ℝ≥0) (y' : Fin N → ℝ) : Prop where
  le : ∀ j, a j ≤ s' j
  leT : ∀ j, s' j ≤ T
  bM : ∀ j, |b j| ≤ M
  sub : ∀ j, Ioc (a j : ℝ) (s' j) ×ˢ Ioc (b j) (y' j) ⊆ Ioc (0 : ℝ) T ×ˢ Ioc (-M) M
  near : ∀ j, ∀ p ∈ Ioc (a j : ℝ) (s' j) ×ˢ Ioc (b j) (y' j), |p.1 - a j| ≤ h ∧ |p.2 - b j| ≤ h
  ex : ∀ p ∈ Ioc (0 : ℝ) T ×ˢ Ioc (-M) M, ∃ j, p ∈ Ioc (a j : ℝ) (s' j) ×ˢ Ioc (b j) (y' j) ∧
    ∀ i, i ≠ j → p ∉ Ioc (a i : ℝ) (s' i) ×ˢ Ioc (b i) (y' i)

private noncomputable def disk (t x : ℝ) (p : ℝ × ℝ) : ℝ := heatKernel (t - p.1) (x - p.2)
private noncomputable def disH {Ω : Type} (γ : ℝ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) (t : ℝ≥0) (x : ℝ)
    (p : ℝ × ℝ) (ω : Ω) : ℝ :=
  Set.indicator (Ioc (0 : ℝ) t) (fun _ => 1) p.1 * (disk t x p * γ (u p.1.toNNReal p.2 ω))
private noncomputable def disS {Ω : Type} {N : ℕ} (a : Fin N → ℝ≥0) (b : Fin N → ℝ)
    (s' : Fin N → ℝ≥0) (y' : Fin N → ℝ) (γ : ℝ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) (t : ℝ≥0) (x : ℝ)
    (p : ℝ × ℝ) (ω : Ω) : ℝ :=
  ∑ j, disk t x (a j, b j) * γ (u (a j) (b j) ω) *
    Set.indicator (Ioc (a j : ℝ) (s' j) ×ˢ Ioc (b j) (y' j)) (fun _ => (1 : ℝ)) p

private lemma dis_nat {z : ℝ} (hz : 0 < z) : ∃ a : ℕ, (a : ℝ) < z ∧ z ≤ a + 1 := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 hz).ne'
  refine ⟨a, Nat.lt_ceil.1 (by omega), ?_⟩
  have := Nat.le_ceil z
  rw [ha] at this
  exact_mod_cast this

private lemma dis_grid (T : ℝ≥0) (M m : ℕ) :
    ∃ (N : ℕ) (q : Fin N → ℚ≥0 × ℚ) (s' : Fin N → ℝ≥0) (y' : Fin N → ℝ),
      DisG T M (1 / ((m : ℝ) + 1)) (fun j => ((q j).1 : ℝ≥0)) (fun j => ((q j).2 : ℝ)) s' y' := by
  have hn : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let e := (finProdFinEquiv (m := ⌈(T : ℝ) * (m + 1)⌉₊) (n := 2 * M * (m + 1))).symm
  have ha : ∀ j, ((((e j).1 : ℕ) : ℝ) < T * (m + 1)) := fun j => Nat.lt_ceil.1 (e j).1.2
  have hb : ∀ j, ((((e j).2 : ℕ) : ℝ) + 1 ≤ 2 * M * (m + 1)) := fun j => by
    exact_mod_cast (e j).2.2
  refine ⟨_, fun j => ((((e j).1 : ℕ) : ℚ≥0) / (m + 1), (((e j).2 : ℕ) : ℚ) / (m + 1) - M),
    fun j => min ((((e j).1 : ℕ) + 1) / (m + 1)) T, fun j => (((e j).2 : ℕ) + 1) / (m + 1) - M, ?_⟩
  have hmem : ∀ j (p : ℝ × ℝ), p ∈ Ioc (((((((e j).1 : ℕ) : ℚ≥0) / (m + 1) : ℚ≥0) : ℝ≥0)) : ℝ)
      ((min ((((e j).1 : ℕ) + 1) / (m + 1)) T : ℝ≥0) : ℝ) ×ˢ
      Ioc ((((((e j).2 : ℕ) : ℚ) / (m + 1) - M : ℚ)) : ℝ) ((((e j).2 : ℕ) + 1) / (m + 1) - M) ↔
      ((((e j).1 : ℕ) : ℝ) < p.1 * (m + 1) ∧ p.1 * (m + 1) ≤ ((e j).1 : ℕ) + 1 ∧ p.1 ≤ T) ∧
      (((e j).2 : ℕ) : ℝ) < (p.2 + M) * (m + 1) ∧ (p.2 + M) * (m + 1) ≤ ((e j).2 : ℕ) + 1 := by
    intro j p
    simp only [mem_prod, mem_Ioc]
    push_cast
    rw [le_min_iff, div_lt_iff₀ hn, le_div_iff₀ hn, sub_lt_iff_lt_add, div_lt_iff₀ hn,
      le_sub_iff_add_le, le_div_iff₀ hn]
  refine ⟨fun j => ?_, fun j => min_le_right _ _, fun j => ?_, fun j p hp => ?_, fun j p hp => ?_,
    fun p hp => ?_⟩
  · refine le_min ?_ ?_
    · rw [← NNReal.coe_le_coe]
      push_cast
      gcongr
      linarith
    · rw [← NNReal.coe_le_coe]
      push_cast
      rw [div_le_iff₀ hn]
      exact (ha j).le
  · push_cast
    have h1 : (0 : ℝ) ≤ ((e j).2 : ℕ) / ((m : ℝ) + 1) := by positivity
    have h2 : (((e j).2 : ℕ) : ℝ) / ((m : ℝ) + 1) ≤ 2 * M := by
      rw [div_le_iff₀ hn]; linarith [hb j]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := (hmem j p).1 hp
    have p1 : 0 < p.1 := by
      by_contra h
      have : p.1 * ((m : ℝ) + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hn.le
      linarith [(Nat.cast_nonneg ((e j).1 : ℕ) : (0 : ℝ) ≤ _)]
    have p2 : 0 < p.2 + M := by
      by_contra h
      have : (p.2 + M) * ((m : ℝ) + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hn.le
      linarith [(Nat.cast_nonneg ((e j).2 : ℕ) : (0 : ℝ) ≤ _)]
    have p3 : p.2 + M ≤ 2 * M := le_of_mul_le_mul_right (h5.trans (hb j)) hn
    exact ⟨⟨p1, h3⟩, by linarith, by linarith⟩
  · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := (hmem j p).1 hp
    push_cast
    constructor
    · rw [show p.1 - (((e j).1 : ℕ) : ℝ) / ((m : ℝ) + 1) =
        (p.1 * (m + 1) - ((e j).1 : ℕ)) / ((m : ℝ) + 1) by field_simp, abs_div, abs_of_pos hn]
      gcongr
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [show p.2 - ((((e j).2 : ℕ) : ℝ) / ((m : ℝ) + 1) - M) =
        ((p.2 + M) * (m + 1) - ((e j).2 : ℕ)) / ((m : ℝ) + 1) by field_simp; ring, abs_div,
        abs_of_pos hn]
      gcongr
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    obtain ⟨i, i1, i2⟩ := dis_nat (mul_pos h1 hn)
    obtain ⟨k, k1, k2⟩ := dis_nat (mul_pos (show 0 < p.2 + M by linarith) hn)
    have hi : i < ⌈(T : ℝ) * (m + 1)⌉₊ := Nat.lt_ceil.2 (i1.trans_le (by gcongr))
    have hk : k < 2 * M * (m + 1) := by
      have : (k : ℝ) < 2 * M * (m + 1) := k1.trans_le (by
        refine mul_le_mul_of_nonneg_right ?_ hn.le
        linarith)
      exact_mod_cast this
    refine ⟨e.symm (⟨i, hi⟩, ⟨k, hk⟩), ?_, fun j hj hp => ?_⟩
    · rw [hmem]
      simp only [Equiv.apply_symm_apply]
      exact ⟨⟨i1, i2, h2⟩, k1, k2⟩
    · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := (hmem j p).1 hp
      refine hj (e.injective ?_)
      rw [Equiv.apply_symm_apply]
      ext
      · have q1 : ((e j).1 : ℕ) < i + 1 := by exact_mod_cast h1.trans_le i2
        have q2 : i < ((e j).1 : ℕ) + 1 := by exact_mod_cast i1.trans_le h2
        exact (by omega : ((e j).1 : ℕ) = i)
      · have q1 : ((e j).2 : ℕ) < k + 1 := by exact_mod_cast h4.trans_le k2
        have q2 : k < ((e j).2 : ℕ) + 1 := by exact_mod_cast k1.trans_le h5
        exact (by omega : ((e j).2 : ℕ) = k)

private lemma dis_uc {K : Set (ℝ × ℝ)} (hK : IsCompact K) {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g K)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ p ∈ K, ∀ p' ∈ K, |p.1 - p'.1| ≤ h →
      |p.2 - p'.2| ≤ h → |g p - g p'| ≤ ε := by
  obtain ⟨d, hd, H⟩ := Metric.uniformContinuousOn_iff_le.1
    (hK.uniformContinuousOn_of_continuous hg) ε hε
  filter_upwards [Ioo_mem_nhdsGT hd] with h hh p hp p' hp' h1 h2
  have := H p hp p' hp' (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le (h1.trans hh.2.le) (h2.trans hh.2.le))
  rwa [Real.dist_eq] at this

private lemma dis_bd {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Icc 0 1)) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ a ∈ Icc (0 : ℝ) 1, |γ a| ≤ G := by
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ
  exact ⟨G, (abs_nonneg _).trans (hG 0 (by simp)), hG⟩

private lemma dis_gam {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Icc 0 1)) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      (γ a - γ b) ^ 2 ≤ ζ + L * (a - b) ^ 16 := by
  obtain ⟨G, hG0, hG⟩ := dis_bd hγ
  obtain ⟨d, hd, H⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hγ) (min 1 ζ) (by positivity)
  refine ⟨4 * G ^ 2 / d ^ 16, by positivity, fun a ha b hb => ?_⟩
  rcases lt_or_ge |a - b| d with h | h
  · have h1 := H a ha b hb (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at h1
    have h2 : |γ a - γ b| ≤ 1 := h1.le.trans (min_le_left _ _)
    have h3 : |γ a - γ b| ≤ ζ := h1.le.trans (min_le_right _ _)
    have h4 : (γ a - γ b) ^ 2 ≤ ζ := by
      rw [← sq_abs]; nlinarith [abs_nonneg (γ a - γ b)]
    have h5 : 0 ≤ 4 * G ^ 2 / d ^ 16 * (a - b) ^ 16 := by positivity
    linarith
  · have h1 : d ^ 16 ≤ (a - b) ^ 16 := by
      rw [← Even.pow_abs (by decide : Even 16) (a - b)]
      exact pow_le_pow_left₀ hd.le h 16
    have h2 : 4 * G ^ 2 ≤ 4 * G ^ 2 / d ^ 16 * (a - b) ^ 16 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (γ a - γ b) ^ 2 ≤ 4 * G ^ 2 := by
      have := abs_le.1 (hG a ha)
      have := abs_le.1 (hG b hb)
      nlinarith
    linarith

private lemma dis_sq {z e : ℝ} (h : |z| ≤ e) (h1 : e ≤ 1) : z ^ 2 ≤ e := by
  rw [← sq_abs]
  nlinarith [abs_nonneg z]
private lemma dis_alg (k l a b : ℝ) :
    (k * a - l * b) ^ 2 ≤ 2 * ((k - l) ^ 2 * a ^ 2) + 2 * (l ^ 2 * (a - b) ^ 2) := by
  nlinarith [sq_nonneg ((k - l) * a - l * (a - b))]

/-- uniform mean-square continuity of `k γ(u)` on a box -/
private lemma dis_claim {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (C : ℝ → ℝ) {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Icc 0 1))
    (t T : ℝ≥0) (hT : T < t) (x M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (F : Filtration ℝ≥0 mΩ) (ξ : Ω → ℕ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) (r : ℝ), 0 ≤ r → r ≤ h →
      Apx w f C r P F ξ u → ∀ (s s' : ℝ≥0) (y y' : ℝ), s ≤ T → s' ≤ T → |y| ≤ M → |y'| ≤ M →
        |(s : ℝ) - s'| ≤ h → |y - y'| ≤ h →
        ∫⁻ ω, ENNReal.ofReal ((disk t x (s, y) * γ (u s y ω) -
          disk t x (s', y') * γ (u s' y' ω)) ^ 2) ∂P ≤ ENNReal.ofReal ε := by
  obtain ⟨G, hG0, hGb⟩ := dis_bd hγ
  have hKc : IsCompact (Icc (0 : ℝ) T ×ˢ Icc (-M) M) := isCompact_Icc.prod isCompact_Icc
  have hkc : ContinuousOn (disk t x) (Icc (0 : ℝ) T ×ˢ Icc (-M) M) := by
    refine hk_contOn.comp (f := fun p : ℝ × ℝ => (t - p.1, x - p.2)) (by fun_prop) fun p hp => ?_
    exact ⟨sub_pos.2 (lt_of_le_of_lt hp.1.2 (by exact_mod_cast hT)), mem_univ _⟩
  have hhc : ContinuousOn (fun p : ℝ × ℝ => ha p.1 f p.2) (Icc (0 : ℝ) T ×ˢ Icc (-M) M) :=
    (ha_cont hf hfm).mono (prod_mono Icc_subset_Ici_self (subset_univ _))
  obtain ⟨K, hK⟩ := hKc.exists_bound_of_continuousOn hkc
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = ε / 3 / (2 * K ^ 2 + 1) := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := by rw [hζ]; positivity
  have hζ1 : 2 * K ^ 2 * ζ ≤ ε / 3 := by
    rw [hζ, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨L, hL0, hL⟩ := dis_gam hγ hζ0
  obtain ⟨D, hDd⟩ : ∃ D, D = 2 * K ^ 2 * L * 2 ^ 15 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hDd]; positivity
  obtain ⟨η, hηd⟩ : ∃ η, η = min 1 (ε / 3 / (2 * G ^ 2 + D + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hηd]; positivity
  have hη1 : η ≤ 1 := hηd ▸ min_le_left _ _
  have hη2 : (2 * G ^ 2 + D) * η ≤ ε / 3 := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_right 1 (ε / 3 / (2 * G ^ 2 + D + 1)))
    rw [← hηd] at this
    nlinarith
  have e3 : ∀ᶠ h in 𝓝[>] (0 : ℝ), D * (|C t| * (√h + h + h) ^ 8) ≤ ε / 3 := by
    have hc : Continuous (fun h : ℝ => D * (|C t| * (√h + h + h) ^ 8)) := by fun_prop
    have := hc.tendsto 0
    simp only [Real.sqrt_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at this
    exact (this.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds (by positivity))
  filter_upwards [dis_uc hKc hkc hη0, dis_uc hKc hhc hη0, e3, self_mem_nhdsWithin] with
    h h1 h2 h3 h0 Ω mΩ P F ξ u r hr0 hr hA s s' y y' hs hs' hy hy' hss hyy
  have h0 : 0 < h := h0
  have := hA.prob
  have hp : ((s : ℝ), y) ∈ Icc (0 : ℝ) T ×ˢ Icc (-M) M := ⟨⟨s.2, by exact_mod_cast hs⟩, abs_le.1 hy⟩
  have hp' : ((s' : ℝ), y') ∈ Icc (0 : ℝ) T ×ˢ Icc (-M) M :=
    ⟨⟨s'.2, by exact_mod_cast hs'⟩, abs_le.1 hy'⟩
  have d1 := h1 _ hp _ hp' hss hyy
  have d2 := h2 _ hp _ hp' hss hyy
  have hk' := hK _ hp'
  rw [Real.norm_eq_abs] at hk'
  simp only at d2
  set k := disk t x (s, y)
  set k' := disk t x (s', y')
  set v := ha s f y
  set v' := ha s' f y'
  have hmod : ∫ ω, ((u s y ω - v) - (u s' y' ω - v')) ^ 16 ∂P ≤ |C t| * (√h + h + h) ^ 8 := by
    refine (hA.mod t s s' y y' (by exact_mod_cast hs.trans hT.le)
      (by exact_mod_cast hs'.trans hT.le)).trans ?_
    refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
    refine pow_le_pow_left₀ (by positivity) ?_ 8
    exact add_le_add (add_le_add (Real.sqrt_le_sqrt hss) hyy) hr
  have hum : ∀ s y, Measurable (u s y) := fun s y => (hA.adapted s y).mono (F.le s) le_rfl
  have hDi : Integrable (fun ω => ((u s y ω - v) - (u s' y' ω - v')) ^ 16) P := by
    refine Integrable.of_bound ((((hum s y).sub_const v).sub
      ((hum s' y').sub_const v')).pow_const 16).aestronglyMeasurable (2 ^ 16)
      (ae_of_all _ fun ω => ?_)
    rw [norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 16
    have q1 := hA.mem s y ω
    have q2 := hA.mem s' y' ω
    have q3 := abs_le.1 (d2.trans hη1)
    exact abs_le.2 ⟨by linarith [q1.1, q2.2, q3.1, q3.2], by linarith [q1.2, q2.1, q3.1, q3.2]⟩
  have hpt : ∀ ω, (k * γ (u s y ω) - k' * γ (u s' y' ω)) ^ 2 ≤
      (2 * G ^ 2 * η + 2 * K ^ 2 * ζ + D * η) +
        D * ((u s y ω - v) - (u s' y' ω - v')) ^ 16 := fun ω => by
    have q1 := hA.mem s y ω
    have q2 := hA.mem s' y' ω
    have q3 := hL _ q1 _ q2
    have q4 : (u s y ω - u s' y' ω) ^ 16 ≤
        2 ^ 15 * (((u s y ω - v) - (u s' y' ω - v')) ^ 16 + η) := by
      have a1 := (by decide : Even 16).add_pow_le (a := (u s y ω - v) - (u s' y' ω - v'))
        (b := v - v')
      rw [show (u s y ω - v) - (u s' y' ω - v') + (v - v') = u s y ω - u s' y' ω by ring] at a1
      refine a1.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity))
      rw [← (by decide : Even 16).pow_abs]
      calc |v - v'| ^ 16 ≤ |v - v'| ^ 1 :=
            pow_le_pow_of_le_one (abs_nonneg _) (d2.trans hη1) (by norm_num)
        _ ≤ η := by rw [pow_one]; exact d2
    have q5 : (k - k') ^ 2 ≤ η := dis_sq d1 hη1
    have q6 : γ (u s y ω) ^ 2 ≤ G ^ 2 := sq_le_sq' (abs_le.1 (hGb _ q1)).1 (abs_le.1 (hGb _ q1)).2
    have q7 : k' ^ 2 ≤ K ^ 2 := sq_le_sq' (abs_le.1 hk').1 (abs_le.1 hk').2
    have q8 : (k * γ (u s y ω) - k' * γ (u s' y' ω)) ^ 2 ≤ 2 * ((k - k') ^ 2 * γ (u s y ω) ^ 2) +
        2 * (k' ^ 2 * (γ (u s y ω) - γ (u s' y' ω)) ^ 2) := dis_alg _ _ _ _
    have q9 : (k - k') ^ 2 * γ (u s y ω) ^ 2 ≤ η * G ^ 2 :=
      mul_le_mul q5 q6 (sq_nonneg _) hη0.le
    have q10 : k' ^ 2 * (γ (u s y ω) - γ (u s' y' ω)) ^ 2 ≤ K ^ 2 * (ζ + L *
        (2 ^ 15 * (((u s y ω - v) - (u s' y' ω - v')) ^ 16 + η))) :=
      mul_le_mul q7 (q3.trans (add_le_add_right (mul_le_mul_of_nonneg_left q4 hL0) _))
        (sq_nonneg _) (sq_nonneg _)
    generalize ((u s y ω - v) - (u s' y' ω - v')) ^ 16 = X at q10 ⊢
    refine q8.trans ((add_le_add (mul_le_mul_of_nonneg_left q9 zero_le_two)
      (mul_le_mul_of_nonneg_left q10 zero_le_two)).trans (le_of_eq ?_))
    rw [hDd]
    ring
  have hi2 := (integrable_const (μ := P) (2 * G ^ 2 * η + 2 * K ^ 2 * ζ + D * η)).add
    (hDi.const_mul D)
  refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpt ω)).trans ?_
  refine (ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ fun ω => ?_)).symm.le.trans ?_
  · have : 0 ≤ ((u s y ω - v) - (u s' y' ω - v')) ^ 16 := (by decide : Even 16).pow_nonneg _
    simp only [Pi.zero_apply, Pi.add_apply]
    positivity
  · refine ENNReal.ofReal_le_ofReal ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (hDi.const_mul D), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    have := mul_le_mul_of_nonneg_left hmod hD0
    linarith

private lemma dis_Hmeas {Ω : Type} [MeasurableSpace Ω] {γ : ℝ → ℝ} (hγm : Measurable γ)
    {u : ℝ≥0 → ℝ → Ω → ℝ} (hu : Measurable (fun p : (ℝ≥0 × ℝ) × Ω => u p.1.1 p.1.2 p.2))
    (t : ℝ≥0) (x : ℝ) : Measurable (fun z : (ℝ × ℝ) × Ω => disH γ u t x z.1 z.2) := by
  have h1 : Measurable (fun z : (ℝ × ℝ) × Ω => u z.1.1.toNNReal z.1.2 z.2) :=
    hu.comp (f := fun z : (ℝ × ℝ) × Ω => ((z.1.1.toNNReal, z.1.2), z.2)) (by fun_prop)
  have h2 : Measurable (fun z : (ℝ × ℝ) × Ω => disk t x z.1) :=
    hk_meas.comp (f := fun z : (ℝ × ℝ) × Ω => (t - z.1.1, x - z.1.2)) (by fun_prop)
  have h3 : Measurable (fun z : (ℝ × ℝ) × Ω =>
      Set.indicator (Ioc (0 : ℝ) t) (fun _ => (1 : ℝ)) z.1.1) :=
    (measurable_const.indicator measurableSet_Ioc).comp (measurable_fst.comp measurable_fst)
  exact h3.mul (h2.mul (hγm.comp h1))

private lemma dis_Smeas {Ω : Type} [MeasurableSpace Ω] {γ : ℝ → ℝ} (hγm : Measurable γ)
    {u : ℝ≥0 → ℝ → Ω → ℝ} (hu : Measurable (fun p : (ℝ≥0 × ℝ) × Ω => u p.1.1 p.1.2 p.2))
    (t : ℝ≥0) (x : ℝ) {N : ℕ} (a : Fin N → ℝ≥0) (b : Fin N → ℝ)
    (s' : Fin N → ℝ≥0) (y' : Fin N → ℝ) :
    Measurable (fun z : (ℝ × ℝ) × Ω => disS a b s' y' γ u t x z.1 z.2) := by
  refine Finset.measurable_sum _ fun j _ => ?_
  have h1 : Measurable (fun z : (ℝ × ℝ) × Ω => u (a j) (b j) z.2) :=
    hu.comp (f := fun z : (ℝ × ℝ) × Ω => ((a j, b j), z.2)) (by fun_prop)
  exact (measurable_const.mul (hγm.comp h1)).mul ((measurable_const.indicator
    (measurableSet_Ioc.prod measurableSet_Ioc)).comp measurable_fst)

/-- the box part of the mean-square error -/
private lemma dis_box {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : ℝ → ℝ} (hγm : Measurable γ)
    {u : ℝ≥0 → ℝ → Ω → ℝ} (hu : Measurable (fun p : (ℝ≥0 × ℝ) × Ω => u p.1.1 p.1.2 p.2))
    {t T : ℝ≥0} (hT : T < t) (x : ℝ) {M h : ℝ} {N : ℕ} {a : Fin N → ℝ≥0} {b : Fin N → ℝ}
    {s' : Fin N → ℝ≥0} {y' : Fin N → ℝ} (hG : DisG T M h a b s' y') {ε : ℝ}
    (hc : ∀ (s s' : ℝ≥0) (y y' : ℝ), s ≤ T → s' ≤ T → |y| ≤ M → |y'| ≤ M →
        |(s : ℝ) - s'| ≤ h → |y - y'| ≤ h →
        ∫⁻ ω, ENNReal.ofReal ((disk t x (s, y) * γ (u s y ω) -
          disk t x (s', y') * γ (u s' y' ω)) ^ 2) ∂P ≤ ENNReal.ofReal ε) :
    ∫⁻ ω, (∫⁻ p in Ioc (0 : ℝ) T ×ˢ Ioc (-M) M,
      ENNReal.ofReal ((disS a b s' y' γ u t x p ω - disH γ u t x p ω) ^ 2)) ∂P ≤
      ENNReal.ofReal ε * volume (Ioc (0 : ℝ) T ×ˢ Ioc (-M) M) := by
  have hm : Measurable (fun z : Ω × (ℝ × ℝ) =>
      ENNReal.ofReal ((disS a b s' y' γ u t x z.2 z.1 - disH γ u t x z.2 z.1) ^ 2)) := by
    have h1 := (dis_Smeas hγm hu t x a b s' y').comp measurable_swap
    have h2 := (dis_Hmeas hγm hu t x).comp measurable_swap
    exact ((h1.sub h2).pow_const 2).ennreal_ofReal
  rw [lintegral_lintegral_swap hm.aemeasurable, ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun p hp => ?_
  obtain ⟨j, hj, hij⟩ := hG.ex p hp
  have hp1 : 0 < p.1 := hp.1.1
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (hc (a j) p.1.toNNReal (b j) p.2
    ((hG.le j).trans (hG.leT j)) (Real.toNNReal_le_iff_le_coe.2 hp.1.2) (hG.bM j)
    (abs_le.2 ⟨hp.2.1.le, hp.2.2⟩) ?_ ?_)
  · have e1 : disS a b s' y' γ u t x p ω = disk t x (a j, b j) * γ (u (a j) (b j) ω) := by
      unfold disS
      rw [Finset.sum_eq_single j, Set.indicator_of_mem hj, mul_one]
      · intro i _ hi
        rw [Set.indicator_of_notMem (hij i hi), mul_zero]
      · simp
    have e2 : disH γ u t x p ω =
        disk t x ((p.1.toNNReal : ℝ), p.2) * γ (u p.1.toNNReal p.2 ω) := by
      unfold disH
      rw [Set.indicator_of_mem, one_mul, Real.coe_toNNReal _ hp1.le]
      exact ⟨hp1, hp.1.2.trans (by exact_mod_cast hT.le)⟩
    rw [e1, e2]
  · rw [Real.coe_toNNReal _ hp1.le, abs_sub_comm]
    exact (hG.near j p hj).1
  · rw [abs_sub_comm]
    exact (hG.near j p hj).2

private lemma dis_off {Ω : Type} {γ : ℝ → ℝ} {u : ℝ≥0 → ℝ → Ω → ℝ}
    {t T : ℝ≥0} {x : ℝ} {M h : ℝ} {N : ℕ} {a : Fin N → ℝ≥0} {b : Fin N → ℝ}
    {s' : Fin N → ℝ≥0} {y' : Fin N → ℝ} (hG : DisG T M h a b s' y') {p : ℝ × ℝ}
    (hp : p ∉ Ioc (0 : ℝ) T ×ˢ Ioc (-M) M) (ω : Ω) : disS a b s' y' γ u t x p ω = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Set.indicator_of_notMem (fun h => hp (hG.sub j h)), mul_zero]

private lemma dis_kmeas (t x : ℝ) : Measurable (disk t x) :=
  hk_meas.comp (f := fun p : ℝ × ℝ => (t - p.1, x - p.2)) (by fun_prop)

private lemma dis_k0 (t x : ℝ) (p : ℝ × ℝ) : 0 ≤ disk t x p := hk_nonneg _ _

private lemma dis_kle {r : ℝ} (hr : r ≤ 0) (y : ℝ) : heatKernel r y = 0 := by
  unfold heatKernel
  split_ifs
  · rfl
  · rw [Real.sqrt_eq_zero_of_nonpos, div_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hr

private lemma dis_kI (r x : ℝ) : ∫ y, heatKernel r (x - y) ≤ 1 := by
  rcases lt_or_ge 0 r with h | h
  · exact (hk_integral h x).le
  · simp [dis_kle h]

private lemma dis_ksq (r x : ℝ) : Integrable (fun y => heatKernel r (x - y) ^ 2) ∧
    ∫ y, heatKernel r (x - y) ^ 2 ≤ r ^ (-(1/2) : ℝ) := by
  rcases lt_or_ge 0 r with h | h
  · have hb : ∀ y, heatKernel r (x - y) ^ 2 ≤ r ^ (-(1/2) : ℝ) * heatKernel r (x - y) := fun y => by
      have := hk_le_one_div_sqrt h (x - y)
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg h.le] at this
      rw [sq]
      exact mul_le_mul_of_nonneg_right this (hk_nonneg _ _)
    have hi := (hk_integrable r x).const_mul (r ^ (-(1/2) : ℝ))
    have hm : Measurable fun y => heatKernel r (x - y) ^ 2 :=
      ((hk_cont r).measurable.comp (measurable_const.sub measurable_id)).pow_const 2
    have h2 : Integrable (fun y => heatKernel r (x - y) ^ 2) :=
      hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hb y)
    refine ⟨h2, (integral_mono h2 hi hb).trans ?_⟩
    rw [integral_const_mul, hk_integral h, mul_one]
  · rcases h.lt_or_eq with h' | h'
    · simp only [dis_kle h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      refine ⟨integrable_zero _ _ _, ?_⟩
      rw [integral_zero, Real.rpow_def_of_neg h']
      rw [show -(1/2:ℝ) * Real.pi = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two,
        mul_zero]
    · subst h'
      simp [dis_kle le_rfl]

private lemma dis_kint (t : ℝ≥0) (x : ℝ) : IntegrableOn (disk t x) (Ioc (0 : ℝ) t ×ˢ univ) := by
  unfold IntegrableOn
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    integrable_prod_iff (dis_kmeas t x).aestronglyMeasurable]
  refine ⟨ae_of_all _ fun s => hk_integrable (t - s) x, Integrable.mono' (integrable_const (1 : ℝ))
    (dis_kmeas t x).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (ae_of_all _ fun s => ?_)⟩
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun y => ?_))) (dis_kI (t - s) x)
  exact Real.norm_of_nonneg (hk_nonneg _ _)
private lemma dis_k2int (t : ℝ≥0) (x : ℝ) :
    IntegrableOn (fun p => disk t x p ^ 2) (Ioc (0 : ℝ) t ×ˢ univ) := by
  unfold IntegrableOn
  have hm := (dis_kmeas t x).pow_const 2
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    integrable_prod_iff hm.aestronglyMeasurable]
  have hi : IntegrableOn (fun s : ℝ => ((t : ℝ) - s) ^ (-(1/2) : ℝ)) (Ioc 0 t) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := (t : ℝ)) (b := 0)
      (show (-1 : ℝ) < -(1/2) by norm_num)).comp_sub_left t
    rw [sub_self, sub_zero] at this
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le t.2).1 this
  refine ⟨ae_of_all _ fun s => (dis_ksq (t - s) x).1, Integrable.mono' hi
    hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (ae_of_all _ fun s => ?_)⟩
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun y => ?_))) (dis_ksq (t - s) x).2
  exact Real.norm_of_nonneg (sq_nonneg _)

/-- the mass of an integrable function outside the exhausting boxes -/
private lemma dis_tail {t : ℝ≥0} {g : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g (Ioc (0 : ℝ) t ×ˢ univ)) :
    Tendsto (fun n : ℕ => ∫ p in Ioc (0 : ℝ) t ×ˢ univ,
      Set.indicator (Ioc (0 : ℝ) ((t - t / (n + 2) : ℝ≥0) : ℝ) ×ˢ Ioc (-(n : ℝ)) n)ᶜ g p)
      atTop (𝓝 0) := by
  have hz : (∫ p in Ioc (0 : ℝ) t ×ˢ (univ : Set ℝ), (0 : ℝ)) = 0 := by simp
  refine (congrArg 𝓝 hz) ▸ tendsto_integral_of_dominated_convergence (fun p => ‖g p‖)
    (fun n => ?_) hg.norm (fun n => ae_of_all _ fun p => norm_indicator_le_norm_self g p) ?_
  · exact hg.aestronglyMeasurable.indicator (measurableSet_Ioc.prod measurableSet_Ioc).compl
  have h1 : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioc (0 : ℝ) t ×ˢ univ)), p.1 ≠ t := by
    refine ae_restrict_of_ae ?_
    have : ∀ᵐ s : ℝ, s ≠ t := compl_mem_ae_iff.2 (measure_singleton _)
    exact Measure.quasiMeasurePreserving_fst.ae this
  filter_upwards [h1, ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp hq
  refine tendsto_const_nhds.congr' ?_
  have hlt : p.1 < t := lt_of_le_of_ne hq.1.2 hp
  have h2 : Tendsto (fun n : ℕ => (t : ℝ) - t / ((n : ℝ) + 2)) atTop (𝓝 (t - 0)) := by
    refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  rw [sub_zero] at h2
  filter_upwards [h2.eventually (lt_mem_nhds hlt), eventually_gt_atTop ⌈|p.2|⌉₊] with n hn hn2
  have h3 := abs_lt.1 (Nat.lt_of_ceil_lt hn2)
  rw [Set.indicator_of_notMem]
  rw [notMem_compl_iff]
  refine ⟨⟨hq.1.1, ?_⟩, h3.1, h3.2.le⟩
  rw [NNReal.coe_sub (div_le_self t.2 (by
    rw [← NNReal.coe_le_coe]; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))]
  push_cast
  exact hn.le

private lemma dis_intle {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → ℝ}
    (hg : ∀ ω, 0 ≤ g ω) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P ≤ ENNReal.ofReal δ) :
    ∫ ω, g ω ∂P ≤ δ := by
  by_cases hi : Integrable g P
  · rw [← ENNReal.ofReal_le_ofReal_iff hδ, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hg)]
    exact h
  · rwa [integral_undef hi]

/-- noise: from the box to the whole space -/
private lemma dis_noise {Ω : Type}
    {γ : ℝ → ℝ} {G : ℝ} (hGb : ∀ a ∈ Icc (0 : ℝ) 1, |γ a| ≤ G) {u : ℝ≥0 → ℝ → Ω → ℝ}
    (hum : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1) {t T : ℝ≥0} (x : ℝ) {M h : ℝ}
    {N : ℕ} {a : Fin N → ℝ≥0} {b : Fin N → ℝ}
    {s' : Fin N → ℝ≥0} {y' : Fin N → ℝ} (hG : DisG T M h a b s' y') {η : ℝ}
    (hη : ∫ p in Ioc (0 : ℝ) t ×ˢ univ, Set.indicator (Ioc (0 : ℝ) T ×ˢ Ioc (-M) M)ᶜ
      (fun p => disk t x p ^ 2) p ≤ η) (ω : Ω) :
    ∫⁻ p, ENNReal.ofReal ((disS a b s' y' γ u t x p ω - disH γ u t x p ω) ^ 2) ≤
      (∫⁻ p in Ioc (0 : ℝ) T ×ˢ Ioc (-M) M,
        ENNReal.ofReal ((disS a b s' y' γ u t x p ω - disH γ u t x p ω) ^ 2)) +
      ENNReal.ofReal (G ^ 2 * η) := by
  have hB : MeasurableSet (Ioc (0 : ℝ) T ×ˢ Ioc (-M) M) := measurableSet_Ioc.prod measurableSet_Ioc
  have hQ : MeasurableSet (Ioc (0 : ℝ) t ×ˢ (univ : Set ℝ)) := measurableSet_Ioc.prod .univ
  rw [← lintegral_add_compl _ hB]
  refine add_le_add_right ?_ _
  rw [← lintegral_indicator hB.compl]
  have hi : Integrable (fun p => G ^ 2 * Set.indicator (Ioc (0 : ℝ) t ×ˢ univ)
      (Set.indicator (Ioc (0 : ℝ) T ×ˢ Ioc (-M) M)ᶜ (fun p => disk t x p ^ 2)) p) := by
    refine Integrable.const_mul ?_ _
    rw [integrable_indicator_iff hQ]
    exact (dis_k2int t x).indicator hB.compl
  have h0 : ∀ p, 0 ≤ Set.indicator (Ioc (0 : ℝ) t ×ˢ univ)
      (Set.indicator (Ioc (0 : ℝ) T ×ˢ Ioc (-M) M)ᶜ (fun p => disk t x p ^ 2)) p := fun p =>
    Set.indicator_nonneg (fun p _ => Set.indicator_nonneg (fun p _ => sq_nonneg _) p) p
  refine le_trans (lintegral_mono (g := fun p => ENNReal.ofReal (G ^ 2 * Set.indicator
    (Ioc (0 : ℝ) t ×ˢ univ) (Set.indicator (Ioc (0 : ℝ) T ×ˢ Ioc (-M) M)ᶜ
      (fun p => disk t x p ^ 2)) p)) fun p => ?_) ?_
  · by_cases hp : p ∈ Ioc (0 : ℝ) T ×ˢ Ioc (-M) M
    · rw [Set.indicator_of_notMem (notMem_compl_iff.2 hp)]
      exact zero_le
    rw [Set.indicator_of_mem (mem_compl hp)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dis_off hG hp, zero_sub, neg_sq]
    unfold disH
    by_cases hq : p.1 ∈ Ioc (0 : ℝ) t
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (show p ∈ Ioc (0 : ℝ) t ×ˢ univ from
        ⟨hq, mem_univ _⟩), Set.indicator_of_mem (mem_compl hp), one_mul, mul_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact sq_le_sq' (abs_le.1 (hGb _ (hum _ _ _))).1 (abs_le.1 (hGb _ (hum _ _ _))).2
    · rw [Set.indicator_of_notMem hq, zero_mul, zero_pow (by norm_num)]
      exact mul_nonneg (sq_nonneg _) (h0 p)
  · rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun p =>
      mul_nonneg (sq_nonneg _) (h0 p)), integral_const_mul, integral_indicator hQ]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hη (sq_nonneg _))

private lemma dis_cs {X : Type*} [MeasurableSpace X] (μ : Measure X) {g : X → ℝ≥0∞}
    (hg : AEMeasurable g μ) : (∫⁻ p, g p ∂μ) ^ 2 ≤ μ univ * ∫⁻ p, g p ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hg
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  refine (pow_le_pow_left₀ zero_le h 2).trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num
  rw [mul_comm]

/-- drift: pathwise bound of the squared error -/
private lemma dis_drift {Ω : Type} [mΩ : MeasurableSpace Ω]
    {γ : ℝ → ℝ} (hγm : Measurable γ) {G : ℝ} (hG0 : 0 ≤ G) (hGb : ∀ a ∈ Icc (0 : ℝ) 1, |γ a| ≤ G)
    {u : ℝ≥0 → ℝ → Ω → ℝ} (hu : Measurable (fun p : (ℝ≥0 × ℝ) × Ω => u p.1.1 p.1.2 p.2))
    (hum : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1)
    {t T : ℝ≥0} (x : ℝ) {M h : ℝ} {N : ℕ} {a : Fin N → ℝ≥0} {b : Fin N → ℝ}
    {s' : Fin N → ℝ≥0} {y' : Fin N → ℝ} (hG : DisG T M h a b s' y') {η : ℝ}
    (hη : ∫ p in Ioc (0 : ℝ) t ×ˢ univ, Set.indicator (Ioc (0 : ℝ) T ×ˢ Ioc (-M) M)ᶜ
      (fun p => disk t x p) p ≤ η) (ω : Ω) :
    ENNReal.ofReal (((∑ j, disk t x (a j, b j) *
        (volume (Ioc (a j : ℝ) (s' j) ×ˢ Ioc (b j) (y' j))).toReal * γ (u (a j) (b j) ω))
        - dr γ u t x ω) ^ 2) ≤
      2 * volume (Ioc (0 : ℝ) T ×ˢ Ioc (-M) M) * (∫⁻ p in Ioc (0 : ℝ) T ×ˢ Ioc (-M) M,
        ENNReal.ofReal ((disS a b s' y' γ u t x p ω - disH γ u t x p ω) ^ 2)) +
      ENNReal.ofReal (2 * (G * η) ^ 2) := by
  have hB : MeasurableSet (Ioc (0 : ℝ) T ×ˢ Ioc (-M) M) := measurableSet_Ioc.prod measurableSet_Ioc
  have hQ : MeasurableSet (Ioc (0 : ℝ) t ×ˢ (univ : Set ℝ)) := measurableSet_Ioc.prod .univ
  have hcell : ∀ j, MeasurableSet (Ioc (a j : ℝ) (s' j) ×ˢ Ioc (b j) (y' j)) := fun j =>
    measurableSet_Ioc.prod measurableSet_Ioc
  have hHe : ∀ p, disH γ u t x p ω = Set.indicator (Ioc (0 : ℝ) t ×ˢ univ)
      (fun p => disk t x p * γ (u p.1.toNNReal p.2 ω)) p := fun p => by
    unfold disH
    by_cases hq : p.1 ∈ Ioc (0 : ℝ) t
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (show p ∈ Ioc (0 : ℝ) t ×ˢ univ from
        ⟨hq, mem_univ _⟩), one_mul]
    · rw [Set.indicator_of_notMem hq, zero_mul, Set.indicator_of_notMem
        (show p ∉ Ioc (0 : ℝ) t ×ˢ univ from fun h => hq h.1)]
  have hHb : ∀ p, ‖disH γ u t x p ω‖ ≤
      G * Set.indicator (Ioc (0 : ℝ) t ×ˢ univ) (disk t x) p := fun p => by
    rw [hHe]
    by_cases hq : p ∈ Ioc (0 : ℝ) t ×ˢ (univ : Set ℝ)
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, norm_mul,
        Real.norm_of_nonneg (dis_k0 _ _ _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hGb _ (hum _ _ _)) (dis_k0 _ _ _)
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]
      simp
  have hHm : Measurable fun p => disH γ u t x p ω := (dis_Hmeas hγm hu t x).comp
    (f := fun p : ℝ × ℝ => (p, ω)) (by fun_prop)
  have hki : Integrable (Set.indicator (Ioc (0 : ℝ) t ×ˢ univ) (disk t x)) :=
    (integrable_indicator_iff hQ).2 (dis_kint t x)
  have hHi : Integrable fun p => disH γ u t x p ω :=
    (hki.const_mul G).mono' hHm.aestronglyMeasurable (ae_of_all _ hHb)
  have hcf : ∀ j, volume (Ioc (a j : ℝ) (s' j) ×ˢ Ioc (b j) (y' j)) ≠ ⊤ := fun j => by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  have hSj : ∀ j, Integrable fun p : ℝ × ℝ => disk t x (a j, b j) * γ (u (a j) (b j) ω) *
      Set.indicator (Ioc (a j : ℝ) (s' j) ×ˢ Ioc (b j) (y' j)) (fun _ => (1 : ℝ)) p := fun j =>
    ((integrable_indicator_iff (hcell j)).2 (integrableOn_const (hcf j))).const_mul _
  have hSi : Integrable fun p => disS a b s' y' γ u t x p ω :=
    integrable_finsetSum _ fun j _ => hSj j
  have hSe : ∫ p, disS a b s' y' γ u t x p ω = ∑ j, disk t x (a j, b j) *
      (volume (Ioc (a j : ℝ) (s' j) ×ˢ Ioc (b j) (y' j))).toReal * γ (u (a j) (b j) ω) := by
    unfold disS
    rw [integral_finsetSum _ fun j _ => hSj j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_indicator (hcell j), setIntegral_const, Measure.real]
    simp only [smul_eq_mul, mul_one]
    ring
  have hHd : ∫ p, disH γ u t x p ω = dr γ u t x ω := by
    simp_rw [hHe]
    rw [integral_indicator hQ]
    rfl
  have hDi : Integrable fun p => disS a b s' y' γ u t x p ω - disH γ u t x p ω := hSi.sub hHi
  have hoff : |∫ p in (Ioc (0 : ℝ) T ×ˢ Ioc (-M) M)ᶜ,
      (disS a b s' y' γ u t x p ω - disH γ u t x p ω)| ≤ G * η := by
    rw [← Real.norm_eq_abs, ← integral_indicator hB.compl]
    refine (norm_integral_le_of_norm_le (g := fun p => G * Set.indicator (Ioc (0 : ℝ) t ×ˢ univ)
      (Set.indicator (Ioc (0 : ℝ) T ×ˢ Ioc (-M) M)ᶜ (fun p => disk t x p)) p) ?_
      (ae_of_all _ fun p => ?_)).trans ?_
    · refine Integrable.const_mul ((integrable_indicator_iff hQ).2 ?_) _
      exact (dis_kint t x).indicator hB.compl
    · by_cases hp : p ∈ Ioc (0 : ℝ) T ×ˢ Ioc (-M) M
      · rw [Set.indicator_of_notMem (notMem_compl_iff.2 hp), norm_zero]
        exact mul_nonneg hG0 (Set.indicator_nonneg (fun p _ =>
          Set.indicator_nonneg (fun p _ => dis_k0 _ _ _) p) p)
      · rw [Set.indicator_of_mem (mem_compl hp), dis_off hG hp, zero_sub, norm_neg,
          Set.indicator_indicator, Set.inter_comm, ← Set.indicator_indicator,
          Set.indicator_of_mem (mem_compl hp)]
        exact hHb p
    · rw [integral_const_mul, integral_indicator hQ]
      exact mul_le_mul_of_nonneg_left hη hG0
  rw [← hSe, ← hHd, ← integral_sub hSi hHi, ← integral_add_compl hB hDi]
  set I := ∫ p in Ioc (0 : ℝ) T ×ˢ Ioc (-M) M, (disS a b s' y' γ u t x p ω - disH γ u t x p ω)
  set J := ∫ p in (Ioc (0 : ℝ) T ×ˢ Ioc (-M) M)ᶜ, (disS a b s' y' γ u t x p ω - disH γ u t x p ω)
  have h1 : (I + J) ^ 2 ≤ 2 * I ^ 2 + 2 * (G * η) ^ 2 := by
    have : J ^ 2 ≤ (G * η) ^ 2 := sq_le_sq' (abs_le.1 hoff).1 (abs_le.1 hoff).2
    nlinarith [sq_nonneg (I - J)]
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add_left ?_ _
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_assoc]
  refine mul_le_mul_right ?_ _
  have h2 : ∀ z : ℝ, ENNReal.ofReal (z ^ 2) = ‖z‖ₑ ^ 2 := fun z => by
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), Real.eNorm_eq_ofReal_abs]
  simp_rw [h2]
  refine (pow_le_pow_left₀ zero_le (eNorm_integral_le_lintegral_eNorm _) 2).trans ?_
  refine (dis_cs _ hDi.aestronglyMeasurable.restrict.eNorm).trans (le_of_eq ?_)
  rw [Measure.restrict_apply_univ]

private theorem disc {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (C : ℝ → ℝ) (β : ℝ → ℝ) (hβ : ContinuousOn β (Icc 0 1))
    (hβm : Measurable β) (t : ℝ≥0) (ht : 0 < (t : ℝ)) (x : ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (N : ℕ) (q : Fin N → ℚ≥0 × ℚ) (s' : Fin N → ℝ≥0) (y' : Fin N → ℝ) (c e : Fin N → ℝ) (r₀ : ℝ),
      0 < r₀ ∧ (∀ j, ((q j).1 : ℝ≥0) ≤ s' j) ∧ (∀ j, s' j ≤ t) ∧
      ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (ξ : Ω → ℕ → ℝ)
        (u : ℝ≥0 → ℝ → Ω → ℝ) (r : ℝ), 0 ≤ r → r ≤ r₀ → Apx w f C r P F ξ u →
        (∫⁻ ω, ∫⁻ p, ENNReal.ofReal (((∑ j, c j * wfNoise (u ((q j).1 : ℝ≥0) ((q j).2 : ℝ) ω) *
            Set.indicator (Ioc (((q j).1 : ℝ≥0) : ℝ) (s' j : ℝ) ×ˢ Ioc ((q j).2 : ℝ) (y' j))
              (fun _ => (1 : ℝ)) p) - noiseIntegrand u t x p ω) ^ 2) ∂volume ∂P ≤
                  ENNReal.ofReal δ) ∧
        ∫ ω, ((∑ j, e j * β (u ((q j).1 : ℝ≥0) ((q j).2 : ℝ) ω)) - dr β u t x ω) ^ 2 ∂P ≤ δ := by
  have ht' : 0 < t := by exact_mod_cast ht
  have hσ : ContinuousOn wfNoise (Icc 0 1) := by unfold wfNoise; fun_prop
  have hσm : Measurable wfNoise := by unfold wfNoise; fun_prop
  obtain ⟨G, hG0, hGb⟩ := dis_bd hβ
  obtain ⟨S, hS0, hSb⟩ := dis_bd hσ
  have e1 := (dis_tail (dis_k2int t x)).eventually (ge_mem_nhds
    (show (0 : ℝ) < δ / 2 / (S ^ 2 + 1) by positivity))
  have e2 := (dis_tail (dis_kint t x)).eventually (ge_mem_nhds
    (show (0 : ℝ) < min 1 (δ / 4 / (G ^ 2 + 1)) by positivity))
  obtain ⟨n, hn1, hn2⟩ := (e1.and e2).exists
  set T : ℝ≥0 := t - t / (n + 2) with hTd
  have hT : T < t := tsub_lt_self ht' (by positivity)
  set V : ℝ := (volume (Ioc (0 : ℝ) T ×ˢ Ioc (-(n : ℝ)) n)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hVf : volume (Ioc (0 : ℝ) T ×ˢ Ioc (-(n : ℝ)) n) = ENNReal.ofReal V := by
    rw [hV, ENNReal.ofReal_toReal]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  have c1 := dis_claim (w := w) hf hfm C hσ t T hT x n
    (show (0 : ℝ) < δ / 2 / (V + 1) by positivity)
  have c2 := dis_claim (w := w) hf hfm C hβ t T hT x n
    (show (0 : ℝ) < δ / 4 / (V ^ 2 + 1) by positivity)
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, _ := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨this, Eventually.of_forall fun m => by
        simp only [mem_Ioi]; positivity⟩
    exact (h2.eventually (c1.and c2)).exists
  obtain ⟨N, q, s', y', hD⟩ := dis_grid T n m
  refine ⟨N, q, s', y', fun j => disk t x (((q j).1 : ℝ≥0), (q j).2), fun j =>
    disk t x (((q j).1 : ℝ≥0), (q j).2) * (volume (Ioc (((q j).1 : ℝ≥0) : ℝ) (s' j) ×ˢ
      Ioc ((q j).2 : ℝ) (y' j))).toReal, 1 / ((m : ℝ) + 1), by positivity, hD.le,
    fun j => (hD.leT j).trans hT.le, ?_⟩
  intro Ω mΩ P F ξ u r hr0 hr hA
  have := hA.prob
  have b1 := dis_box (P := P) hσm hA.meas hT x hD (hm1 Ω mΩ P F ξ u r hr0 hr hA)
  have b2 := dis_box (P := P) hβm hA.meas hT x hD (hm2 Ω mΩ P F ξ u r hr0 hr hA)
  rw [hVf, ← ENNReal.ofReal_mul (by positivity)] at b1 b2
  constructor
  · refine (lintegral_mono fun ω => dis_noise hSb hA.mem x hD hn1 ω).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    refine (add_le_add_left b1 _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have k1 : δ / 2 / (V + 1) * V ≤ δ / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have k2 : S ^ 2 * (δ / 2 / (S ^ 2 + 1)) ≤ δ / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith
  · refine dis_intle (fun ω => sq_nonneg _) hδ.le ?_
    refine (lintegral_mono fun ω => dis_drift hβm hG0 hGb hA.meas hA.mem x hD hn2 ω).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, hVf]
    rw [lintegral_const_mul' _ _ (by finiteness)]
    refine (add_le_add_left (mul_le_mul_right b2 _) _).trans ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have k1 : 2 * V * (δ / 4 / (V ^ 2 + 1) * V) ≤ δ / 2 := by
      rw [show 2 * V * (δ / 4 / (V ^ 2 + 1) * V) = (δ / 2 * V ^ 2) / (V ^ 2 + 1) by ring,
        div_le_iff₀ (by positivity)]; nlinarith
    set μ := min 1 (δ / 4 / (G ^ 2 + 1)) with hμ
    have m0 : 0 < μ := by positivity
    have m1 : μ ≤ 1 := min_le_left _ _
    have m2 : μ * (G ^ 2 + 1) ≤ δ / 4 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have k2 : 2 * (G * μ) ^ 2 ≤ δ / 2 := by
      have : μ ^ 2 ≤ μ := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg G)]
    linarith

/-! ### The limit process -/

/-- continuous functions on the cube: bound and polynomial modulus of continuity -/
private lemma lima_modulus {ι : Type} [Fintype ι] {Φ : (ι → ℝ) → ℝ} (hΦ : Continuous Φ) :
    ∃ K, 0 ≤ K ∧ (∀ a, (∀ i, a i ∈ Icc (0 : ℝ) 1) → |Φ a| ≤ K) ∧ ∀ η > 0, ∃ L, 0 ≤ L ∧
      ∀ a b, (∀ i, a i ∈ Icc (0 : ℝ) 1) → (∀ i, b i ∈ Icc (0 : ℝ) 1) →
        |Φ a - Φ b| ≤ η + L * ∑ i, (a i - b i) ^ 16 := by
  have hc : IsCompact (Set.pi univ fun _ : ι => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuousOn hΦ.continuousOn
  have hK' : ∀ a, (∀ i, a i ∈ Icc (0 : ℝ) 1) → |Φ a| ≤ max K 0 := fun a ha =>
    (hK a (Set.mem_univ_pi.2 ha)).trans (le_max_left _ _)
  refine ⟨max K 0, le_max_right _ _, hK', fun η hη => ?_⟩
  have hu := hc.uniformContinuousOn_of_continuous hΦ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, h⟩ := hu η hη
  refine ⟨2 * max K 0 / δ ^ 16, by positivity, fun a b ha hb => ?_⟩
  have hs : ∀ i, (a i - b i) ^ 16 ≤ ∑ i, (a i - b i) ^ 16 := fun i =>
    Finset.single_le_sum (f := fun i => (a i - b i) ^ 16)
      (fun j _ => Even.pow_nonneg (by decide) _) (Finset.mem_univ i)
  have hs0 : 0 ≤ ∑ i, (a i - b i) ^ 16 :=
    Finset.sum_nonneg fun j _ => Even.pow_nonneg (by decide) _
  by_cases hd : dist a b < δ
  · have := h a (Set.mem_univ_pi.2 ha) b (Set.mem_univ_pi.2 hb) hd
    rw [Real.dist_eq] at this
    have : 0 ≤ 2 * max K 0 / δ ^ 16 * ∑ i, (a i - b i) ^ 16 := by positivity
    linarith
  · have : ∃ i, δ ≤ |a i - b i| := by
      by_contra hcon
      push Not at hcon
      exact hd ((dist_pi_lt_iff hδ).2 fun i => by simpa [Real.dist_eq] using hcon i)
    obtain ⟨i, hi⟩ := this
    have h1 : δ ^ 16 ≤ ∑ i, (a i - b i) ^ 16 := by
      refine le_trans ?_ (hs i)
      calc δ ^ 16 ≤ |a i - b i| ^ 16 := pow_le_pow_left₀ hδ.le hi 16
        _ = _ := Even.pow_abs (by decide) _
    have h2 : 2 * max K 0 ≤ 2 * max K 0 / δ ^ 16 * ∑ i, (a i - b i) ^ 16 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 := abs_sub (Φ a) (Φ b)
    have := hK' a ha
    have := hK' b hb
    linarith

private lemma lima_tail {Ψ : (ℕ → ℝ) → ℝ} (hΨ : Integrable Ψ gI) :
    ∀ ε > 0, ∃ R : ℝ, 0 ≤ R ∧ ∫ x, max (|Ψ x| - R) 0 ∂gI ≤ ε := by
  intro ε hε
  have h : Tendsto (fun n : ℕ => ∫ x, max (|Ψ x| - (n : ℝ)) 0 ∂gI) atTop (𝓝 (∫ _, (0 : ℝ) ∂gI)) :=
      by
    refine tendsto_integral_of_dominated_convergence (fun x => |Ψ x|) (fun n => ?_) hΨ.abs
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · exact ((hΨ.abs.aestronglyMeasurable.aemeasurable.sub_const _).max
        aemeasurable_const).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by have : (0 : ℝ) ≤ n := n.cast_nonneg
                       linarith) (abs_nonneg _)
    · obtain ⟨N, hN⟩ := exists_nat_ge |Ψ x|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      rw [max_eq_right (by linarith)]
  simp only [integral_zero] at h
  obtain ⟨n, hn⟩ := (h.eventually_le_const hε).exists
  exact ⟨n, n.cast_nonneg, hn⟩

private lemma lima_int {ι : Type} [Finite ι] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℕ → ℝ} (hξ : Measurable ξ) (hl : P.map ξ = gI)
    {Φ : (ι → ℝ) → ℝ} (hΦ : Continuous Φ) {K : ℝ}
    (hK : ∀ a, (∀ i, a i ∈ Icc (0 : ℝ) 1) → |Φ a| ≤ K) {Ψ : (ℕ → ℝ) → ℝ}
    (hΨ : Integrable Ψ gI) {U : Ω → ι → ℝ} (hU : Measurable U)
    (hU1 : ∀ ω i, U ω i ∈ Icc (0 : ℝ) 1) : Integrable (fun ω => Φ (U ω) * Ψ (ξ ω)) P := by
  have h1 : Integrable (fun ω => Ψ (ξ ω)) P := by
    rw [← hl] at hΨ
    exact hΨ.comp_measurable hξ
  exact h1.bdd_mul (hΦ.measurable.comp hU).aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa using hK _ (hU1 ω))

private lemma lima_est {ι : Type} [Fintype ι] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℕ → ℝ} (hξ : Measurable ξ) (hl : P.map ξ = gI)
    {Φ : (ι → ℝ) → ℝ} (hΦ : Continuous Φ) {K η L R : ℝ} (_hK0 : 0 ≤ K) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hK : ∀ a, (∀ i, a i ∈ Icc (0 : ℝ) 1) → |Φ a| ≤ K)
    (hm : ∀ a b, (∀ i, a i ∈ Icc (0 : ℝ) 1) → (∀ i, b i ∈ Icc (0 : ℝ) 1) →
        |Φ a - Φ b| ≤ η + L * ∑ i, (a i - b i) ^ 16) {Ψ : (ℕ → ℝ) → ℝ}
    (hΨ : Integrable Ψ gI) {U V : Ω → ι → ℝ} (hU : Measurable U) (hV : Measurable V)
    (hU1 : ∀ ω i, U ω i ∈ Icc (0 : ℝ) 1) (hV1 : ∀ ω i, V ω i ∈ Icc (0 : ℝ) 1) (e : ι → ℝ)
    (he : ∀ i, ∫ ω, (U ω i - V ω i) ^ 16 ∂P ≤ e i) :
    |∫ ω, Φ (U ω) * Ψ (ξ ω) ∂P - ∫ ω, Φ (V ω) * Ψ (ξ ω) ∂P| ≤
      2 * K * ∫ x, max (|Ψ x| - R) 0 ∂gI + R * (η + L * ∑ i, e i) := by
  have iU := lima_int hξ hl hΦ hK hΨ hU hU1
  have iV := lima_int hξ hl hΦ hK hΨ hV hV1
  have iT0 : Integrable (fun x => max (|Ψ x| - R) 0) gI := by
    have : IsProbabilityMeasure gI := by
      rw [← hl]
      exact (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
    exact (hΨ.abs.sub (integrable_const R)).sup (integrable_const 0)
  have iT : Integrable (fun ω => max (|Ψ (ξ ω)| - R) 0) P := by
    rw [← hl] at iT0
    exact iT0.comp_measurable hξ
  have iD : ∀ i, Integrable (fun ω => (U ω i - V ω i) ^ 16) P := fun i => by
    refine Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    have h1 := hU1 ω i
    have h2 := hV1 ω i
    exact pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)
  have iS : Integrable (fun ω => ∑ i, (U ω i - V ω i) ^ 16) P :=
    integrable_finsetSum _ fun i _ => iD i
  have iR : Integrable (fun ω => R * (η + L * ∑ i, (U ω i - V ω i) ^ 16)) P :=
    ((integrable_const η).add (iS.const_mul L)).const_mul R
  rw [← integral_sub iU iV]
  calc |∫ ω, (Φ (U ω) * Ψ (ξ ω) - Φ (V ω) * Ψ (ξ ω)) ∂P|
      ≤ ∫ ω, |Φ (U ω) * Ψ (ξ ω) - Φ (V ω) * Ψ (ξ ω)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (2 * K * max (|Ψ (ξ ω)| - R) 0 + R * (η + L * ∑ i, (U ω i - V ω i) ^ 16)) ∂P := by
        refine integral_mono (iU.sub iV).abs ((iT.const_mul _).add iR) fun ω => ?_
        dsimp only
        rw [← sub_mul, abs_mul]
        have h1 := hm _ _ (hU1 ω) (hV1 ω)
        have h2 : |Φ (U ω) - Φ (V ω)| ≤ 2 * K := by
          have := abs_sub (Φ (U ω)) (Φ (V ω))
          linarith [hK _ (hU1 ω), hK _ (hV1 ω)]
        have h3 : |Ψ (ξ ω)| ≤ max (|Ψ (ξ ω)| - R) 0 + R := by
          linarith [le_max_left (|Ψ (ξ ω)| - R) 0]
        have h4 : 0 ≤ max (|Ψ (ξ ω)| - R) 0 := le_max_right _ _
        have h5 := abs_nonneg (Φ (U ω) - Φ (V ω))
        nlinarith [mul_le_mul_of_nonneg_left h3 h5, mul_le_mul_of_nonneg_right h2 h4,
          mul_le_mul_of_nonneg_left h1 hR]
    _ = 2 * K * ∫ x, max (|Ψ x| - R) 0 ∂gI + R * (η + L * ∑ i, ∫ ω, (U ω i - V ω i) ^ 16 ∂P) := by
        rw [integral_add (iT.const_mul _) iR, integral_const_mul, integral_const_mul,
          integral_add (integrable_const η) (iS.const_mul L), integral_const_mul,
          integral_finsetSum _ fun i _ => iD i]
        congr 2
        · rw [← hl, integral_map hξ.aemeasurable]
          rw [hl]
          exact iT0.aestronglyMeasurable
        · simp
    _ ≤ _ := by
        have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => he i
        gcongr

private lemma lima_ratseq (q : ℝ≥0 × ℝ) : ∃ v : ℕ → ℚ≥0 × ℚ, (∀ k, (((v k).1 : ℝ≥0) : ℝ) ≤ q.1) ∧
    Tendsto (fun k => (((v k).1 : ℝ≥0), ((v k).2 : ℝ))) atTop (𝓝 q) := by
  have h1 : ∃ t : ℕ → ℚ≥0, (∀ k, ((t k : ℝ≥0) : ℝ) ≤ q.1) ∧
      Tendsto (fun k => (t k : ℝ≥0)) atTop (𝓝 q.1) := by
    refine ⟨fun k => (⌊(q.1 : ℝ) * k⌋₊ : ℚ≥0) / k, fun k => ?_, ?_⟩
    · push_cast
      rcases k.eq_zero_or_pos with rfl | hk
      · simp
      · rw [div_le_iff₀ (by exact_mod_cast hk)]
        exact Nat.floor_le (by positivity)
    · rw [← NNReal.tendsto_coe]
      push_cast
      exact (tendsto_nat_floor_mul_div_atTop q.1.2).comp tendsto_natCast_atTop_atTop
  have h2 : ∃ x : ℕ → ℚ, Tendsto (fun k => (x k : ℝ)) atTop (𝓝 q.2) := by
    obtain ⟨x, hx, h⟩ := mem_closure_iff_seq_limit.1 (Rat.denseRange_cast (𝕜 := ℝ) q.2)
    choose y hy using hx
    exact ⟨y, by simpa [hy] using h⟩
  obtain ⟨t, ht, ht'⟩ := h1
  obtain ⟨x, hx⟩ := h2
  exact ⟨fun k => (t k, x k), ht, ht'.prodMk_nhds hx⟩

/-- uniform closeness of `u q` and `u q'` in terms of the modulus -/
private lemma lima_umod {Ω : Type} [mΩ : MeasurableSpace Ω] {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ}
    {f : ℝ → ℝ} {C : ℝ → ℝ} {r : ℝ} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {ξ : Ω → ℕ → ℝ}
    {u : ℝ≥0 → ℝ → Ω → ℝ} (h : Apx w f C r P F ξ u) (T : ℝ) (q q' : ℝ≥0 × ℝ) (hq : (q.1 : ℝ) ≤ T)
    (hq' : (q'.1 : ℝ) ≤ T) :
    ∫ ω, (u q.1 q.2 ω - u q'.1 q'.2 ω) ^ 16 ∂P ≤ 2 ^ 15 * (C T * (Real.sqrt |(q.1 : ℝ) - q'.1| +
      |q.2 - q'.2| + r) ^ 8 + (ha q.1 f q.2 - ha q'.1 f q'.2) ^ 16) := by
  have := h.prob
  have hm : ∀ q : ℝ≥0 × ℝ, Measurable (u q.1 q.2) := fun q =>
    (h.adapted q.1 q.2).mono (F.le _) le_rfl
  have m1 := hm q
  have m2 := hm q'
  have h0 := h.mod T q.1 q'.1 q.2 q'.2 hq hq'
  set a := ha q.1 f q.2
  set b := ha q'.1 f q'.2
  have hbd : ∀ ω, |u q.1 q.2 ω - u q'.1 q'.2 ω| ≤ 1 := fun ω => by
    have h1 := h.mem q.1 q.2 ω
    have h2 := h.mem q'.1 q'.2 ω
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have i1 : Integrable (fun ω => (u q.1 q.2 ω - u q'.1 q'.2 ω) ^ 16) P := by
    refine Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hbd ω)
  have i2 : Integrable (fun ω => ((u q.1 q.2 ω - a) - (u q'.1 q'.2 ω - b)) ^ 16) P := by
    refine Integrable.of_bound (C := (1 + |a - b|) ^ 16) (by fun_prop) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 16
    have : (u q.1 q.2 ω - a) - (u q'.1 q'.2 ω - b) =
        (u q.1 q.2 ω - u q'.1 q'.2 ω) - (a - b) := by ring
    rw [this]
    exact (abs_sub _ _).trans (by linarith [hbd ω])
  calc ∫ ω, (u q.1 q.2 ω - u q'.1 q'.2 ω) ^ 16 ∂P
      ≤ ∫ ω, 2 ^ 15 * (((u q.1 q.2 ω - a) - (u q'.1 q'.2 ω - b)) ^ 16 + (a - b) ^ 16) ∂P := by
        refine integral_mono i1 ((i2.add (integrable_const _)).const_mul _) fun ω => ?_
        have := Even.add_pow_le (n := 16) (by decide) (a := (u q.1 q.2 ω - a) - (u q'.1 q'.2 ω - b))
          (b := a - b)
        have e : (u q.1 q.2 ω - a) - (u q'.1 q'.2 ω - b) + (a - b) =
            u q.1 q.2 ω - u q'.1 q'.2 ω := by ring
        rw [e] at this
        exact this
    _ = 2 ^ 15 * (∫ ω, ((u q.1 q.2 ω - a) - (u q'.1 q'.2 ω - b)) ^ 16 ∂P + (a - b) ^ 16) := by
        rw [integral_const_mul, integral_add i2 (integrable_const _)]
        simp
    _ ≤ _ := by gcongr

/-- convergence of mixed moments along points `q` -/
private def lima_Cv {Ω : ℕ → Type} [mΩ : ∀ n, MeasurableSpace (Ω n)] {Ω' : Type}
    [m' : MeasurableSpace Ω'] (P : ∀ n, Measure (Ω n)) (ξ : ∀ n, Ω n → ℕ → ℝ)
    (u : ∀ n, ℝ≥0 → ℝ → Ω n → ℝ) (P' : Measure Ω') (ξ' : Ω' → ℕ → ℝ) (u' : ℝ≥0 → ℝ → Ω' → ℝ)
    {ι : Type} [Fintype ι] (q : ι → ℝ≥0 × ℝ) : Prop :=
  ∀ (Φ : (ι → ℝ) → ℝ) (Ψ : (ℕ → ℝ) → ℝ), Continuous Φ → Measurable Ψ → Integrable Ψ gI →
    Tendsto (fun n => ∫ ω, Φ (fun i => u n (q i).1 (q i).2 ω) * Ψ (ξ n ω) ∂(P n))
      atTop (𝓝 (∫ ω, Φ (fun i => u' (q i).1 (q i).2 ω) * Ψ (ξ' ω) ∂P'))

private lemma lima_conv {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) {C : ℝ → ℝ} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    {Ω : ℕ → Type} [mΩ : ∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {F : ∀ n, Filtration ℝ≥0 (mΩ n)} {ξ : ∀ n, Ω n → ℕ → ℝ} {u : ∀ n, ℝ≥0 → ℝ → Ω n → ℝ}
    (hA : ∀ n, Apx w f C (r n) (P n) (F n) (ξ n) (u n)) {Ω' : Type} [m' : MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ' : Ω' → ℕ → ℝ} {u' : ℝ≥0 → ℝ → Ω' → ℝ}
    (hξ' : Measurable ξ') (hl' : P'.map ξ' = gI) (hum : ∀ t x, Measurable (u' t x))
    (hu1 : ∀ t x ω, u' t x ω ∈ Icc (0 : ℝ) 1)
    (huc : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => u' p.1 p.2 ω)
    {ι : Type} [Fintype ι] (hrat : ∀ v : ι → ℚ≥0 × ℚ,
      lima_Cv P ξ u P' ξ' u' (fun i => (((v i).1 : ℝ≥0), ((v i).2 : ℝ))))
    (q : ι → ℝ≥0 × ℝ) : lima_Cv P ξ u P' ξ' u' q := by
  intro Φ Ψ hΦ hΨ hΨi
  choose v hv hvl using fun i => lima_ratseq (q i)
  set c : ℕ → ι → ℝ≥0 × ℝ := fun k i => (((v i k).1 : ℝ≥0), ((v i k).2 : ℝ)) with hc
  obtain ⟨K, hK0, hK, hmod⟩ := lima_modulus hΦ
  have hlim' : Tendsto (fun k => ∫ ω, Φ (fun i => u' (c k i).1 (c k i).2 ω) * Ψ (ξ' ω) ∂P') atTop
      (𝓝 (∫ ω, Φ (fun i => u' (q i).1 (q i).2 ω) * Ψ (ξ' ω) ∂P')) := by
    have i1 : Integrable (fun ω => Ψ (ξ' ω)) P' := by
      rw [← hl'] at hΨi
      exact hΨi.comp_measurable hξ'
    refine tendsto_integral_of_dominated_convergence (fun ω => K * |Ψ (ξ' ω)|) (fun k => ?_)
      (i1.abs.const_mul K) (fun k => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · exact ((hΦ.measurable.comp (measurable_pi_iff.2 fun i => hum _ _)).mul
        (hΨ.comp hξ')).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hK _ fun i => hu1 _ _ _) (abs_nonneg _)
    · refine Tendsto.mul_const _ ((hΦ.tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_))
      exact ((huc ω).tendsto (q i)).comp (hvl i)
  -- error terms
  let e : ℕ → ℝ → ι → ℝ := fun k ρ i => 2 ^ 15 * (C (q i).1 *
    (Real.sqrt |((q i).1 : ℝ) - (c k i).1| + |(q i).2 - (c k i).2| + ρ) ^ 8 +
      (ha (q i).1 f (q i).2 - ha (c k i).1 f (c k i).2) ^ 16)
  have hek : ∀ i, Tendsto (fun k => e k 0 i) atTop (𝓝 0) := fun i => by
    have h1 : Tendsto (fun k => ((c k i).1 : ℝ)) atTop (𝓝 (q i).1) :=
      (NNReal.continuous_coe.tendsto _).comp ((continuous_fst.tendsto _).comp (hvl i))
    have h2 : Tendsto (fun k => (c k i).2) atTop (𝓝 (q i).2) :=
      (continuous_snd.tendsto _).comp (hvl i)
    have h3 : Tendsto (fun k => ha (c k i).1 f (c k i).2) atTop (𝓝 (ha (q i).1 f (q i).2)) := by
      have := (ha_cont hf hfm ((q i).1, (q i).2) ⟨(q i).1.2, mem_univ _⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨h1.prodMk_nhds h2, Eventually.of_forall fun k =>
          ⟨(c k i).1.2, mem_univ _⟩⟩)
      exact this
    have h4 := ((((((tendsto_const_nhds (x := ((q i).1 : ℝ))).sub h1).abs.sqrt.add
      ((tendsto_const_nhds (x := (q i).2)).sub h2).abs).add_const 0).pow 8).const_mul
        (C (q i).1)).add (((tendsto_const_nhds (x := ha (q i).1 f (q i).2)).sub h3).pow 16)
    have h5 := h4.const_mul (2 ^ 15)
    simpa [e] using h5
  have hen : ∀ k i, Tendsto (fun n => e k (r n) i) atTop (𝓝 (e k 0 i)) := fun k i => by
    exact ((((hr.const_add _).pow 8).const_mul _).add_const _).const_mul _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR, hτ⟩ := lima_tail hΨi (ε / (8 * (K + 1))) (by positivity)
  obtain ⟨L, hL, hm⟩ := hmod (ε / (4 * (R + 1))) (by positivity)
  have b1 : 2 * K * ∫ x, max (|Ψ x| - R) 0 ∂gI ≤ ε / 4 := by
    calc 2 * K * ∫ x, max (|Ψ x| - R) 0 ∂gI ≤ 2 * K * (ε / (8 * (K + 1))) := by gcongr
      _ = ε / 4 * (K / (K + 1)) := by
        field_simp
        ring
      _ ≤ ε / 4 * 1 := by
        gcongr
        exact (div_le_one (by positivity)).2 (by linarith)
      _ = _ := mul_one _
  have b2 : R * (ε / (4 * (R + 1))) ≤ ε / 4 := by
    calc R * (ε / (4 * (R + 1))) = ε / 4 * (R / (R + 1)) := by
          field_simp
      _ ≤ ε / 4 * 1 := by
        gcongr
        exact (div_le_one (by positivity)).2 (by linarith)
      _ = _ := mul_one _
  have b3 : Tendsto (fun k => R * (L * ∑ i, e k 0 i)) atTop (𝓝 0) := by
    simpa using ((tendsto_finsetSum Finset.univ fun i _ => hek i).const_mul L).const_mul R
  have ev1 := b3.eventually_lt_const (show (0 : ℝ) < ε / 8 by positivity)
  have ev2 := (Metric.tendsto_nhds.1 hlim') (ε / 8) (by positivity)
  obtain ⟨k, hk1, hk2⟩ := (ev1.and ev2).exists
  have b4 : Tendsto (fun n => R * (L * ∑ i, e k (r n) i)) atTop (𝓝 (R * (L * ∑ i, e k 0 i))) :=
    ((tendsto_finsetSum Finset.univ fun i _ => hen k i).const_mul L).const_mul R
  have ev3 := (Metric.tendsto_nhds.1 (hrat (fun i => v i k) Φ Ψ hΦ hΨ hΨi)) (ε / 8) (by positivity)
  filter_upwards [ev3, b4.eventually_lt_const hk1] with n hn1 hn2
  have := (hA n).prob
  have hmu : ∀ q : ℝ≥0 × ℝ, Measurable (u n q.1 q.2) := fun q =>
    ((hA n).adapted q.1 q.2).mono ((F n).le _) le_rfl
  have key := lima_est (hA n).xmeas (hA n).law hΦ hK0 hL hR hK hm hΨi
    (U := fun ω i => u n (q i).1 (q i).2 ω) (V := fun ω i => u n (c k i).1 (c k i).2 ω)
    (measurable_pi_iff.2 fun i => hmu _) (measurable_pi_iff.2 fun i => hmu _)
    (fun ω i => (hA n).mem _ _ _) (fun ω i => (hA n).mem _ _ _) (e k (r n))
    (fun i => lima_umod (hA n) (q i).1 (q i) (c k i) le_rfl (hv i k))
  rw [Real.dist_eq, abs_lt] at hn1 hk2 ⊢
  rw [abs_le] at key
  rw [mul_add] at key
  constructor <;> linarith [key.1, key.2, hn1.1, hn1.2, hk2.1, hk2.2]

/-- index set of the generators of the limiting filtration at time `t` -/
private abbrev LimaS (t : ℝ≥0) : Type := {p : ℝ≥0 × ℝ // p.1 ≤ t} ⊕
  {A : Set (ℝ × ℝ) // IsAdmissible A ∧ A ⊆ Iic (t : ℝ) ×ˢ univ}
private def limaX {Ω : Type} (w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ) (ξ : Ω → ℕ → ℝ)
    (u : ℝ≥0 → ℝ → Ω → ℝ) (t : ℝ≥0) : LimaS t → Ω → ℝ :=
  Sum.elim (fun p => u p.1.1 p.1.2) (fun A ω => w A.1 (ξ ω))

private lemma limaX_meas {Ω : Type} [m : MeasurableSpace Ω] {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ}
    (hw : IsWN w) {ξ : Ω → ℕ → ℝ} (hξ : Measurable ξ) {u : ℝ≥0 → ℝ → Ω → ℝ}
    (hu : ∀ t x, Measurable (u t x)) (t : ℝ≥0) (s : LimaS t) : Measurable (limaX w ξ u t s) := by
  rcases s with p | A
  · exact hu _ _
  · exact (hw.meas _ A.2.1).comp hξ

private def limaF {Ω : Type} [m : MeasurableSpace Ω] {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ}
    (hw : IsWN w) {ξ : Ω → ℕ → ℝ} (hξ : Measurable ξ) {u : ℝ≥0 → ℝ → Ω → ℝ}
    (hu : ∀ t x, Measurable (u t x)) : Filtration ℝ≥0 m where
  seq t := MeasurableSpace.comap (fun ω s => limaX w ξ u t s ω) MeasurableSpace.pi
  mono' s t hst := by
    have h : ∀ j : LimaS t, Measurable[MeasurableSpace.comap (fun ω s => limaX w ξ u t s ω)
        MeasurableSpace.pi] (limaX w ξ u t j) := fun j =>
      (measurable_pi_apply j).comp (comap_measurable (fun ω s => limaX w ξ u t s ω))
    refine Measurable.comap_le (@measurable_pi_iff _ _ _ (_) _ _ |>.2 fun i => ?_)
    rcases i with p | A
    · exact h (Sum.inl ⟨p.1, p.2.trans hst⟩)
    · exact h (Sum.inr ⟨A.1, A.2.1, A.2.2.trans
        (Set.prod_mono (Iic_subset_Iic.2 (by exact_mod_cast hst)) subset_rfl)⟩)
  le' t := Measurable.comap_le (measurable_pi_iff.2 fun i => limaX_meas hw hξ hu t i)

private lemma limaF_meas {Ω : Type} [_m : MeasurableSpace Ω] {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ}
    (hw : IsWN w) {ξ : Ω → ℕ → ℝ} (hξ : Measurable ξ) {u : ℝ≥0 → ℝ → Ω → ℝ}
    (hu : ∀ t x, Measurable (u t x)) (t : ℝ≥0) (s : LimaS t) :
    Measurable[limaF hw hξ hu t] (limaX w ξ u t s) :=
  (measurable_pi_apply s).comp (comap_measurable (fun ω s => limaX w ξ u t s ω))

/-- the independence clause passes to the limit -/
private lemma lima_indep {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ} (hw : IsWN w) {f : ℝ → ℝ}
    {C : ℝ → ℝ} {r : ℕ → ℝ}
    {Ω : ℕ → Type} [mΩ : ∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {F : ∀ n, Filtration ℝ≥0 (mΩ n)} {ξ : ∀ n, Ω n → ℕ → ℝ} {u : ∀ n, ℝ≥0 → ℝ → Ω n → ℝ}
    (hA : ∀ n, Apx w f C (r n) (P n) (F n) (ξ n) (u n)) {Ω' : Type} [m' : MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ' : Ω' → ℕ → ℝ} {u' : ℝ≥0 → ℝ → Ω' → ℝ}
    (hξ' : Measurable ξ') (hl' : P'.map ξ' = gI) (hum : ∀ t x, Measurable (u' t x))
    (hcv : ∀ (ι : Type) [Fintype ι] (q : ι → ℝ≥0 × ℝ), lima_Cv P ξ u P' ξ' u' q) (t : ℝ≥0)
    (A : Set (ℝ × ℝ)) (hAa : IsAdmissible A) (hAt : A ⊆ Ioi (t : ℝ) ×ˢ univ) :
    Indep (MeasurableSpace.comap (fun ω => w A (ξ' ω)) inferInstance) (limaF hw hξ' hum t) P' := by
  have hgp : IsProbabilityMeasure gI := by
    rw [← hl']
    exact (Measure.isProbabilityMeasure_map_iff hξ'.aemeasurable).2 inferInstance
  have hwA := hw.meas A hAa
  refine Indep.symm ?_
  change IndepFun (fun ω s => limaX w ξ' u' t s ω) (fun ω => w A (ξ' ω)) P'
  refine process_indepFun_of_prod_bcf (fun s => (limaX_meas hw hξ' hum t s).aemeasurable)
    (hwA.comp hξ').aemeasurable fun I φ g => ?_
  -- split the product
  let q : I → ℝ≥0 × ℝ := fun s => Sum.elim (fun p => p.1) (fun _ => (0, 0)) s.1
  let Φ : (I → ℝ) → ℝ := fun a => ∏ s, Sum.elim (fun _ => φ s (a s)) (fun _ => 1) s.1
  let Ψ : (ℕ → ℝ) → ℝ := fun x => ∏ s : I, Sum.elim (fun _ => 1) (fun B => φ s (w B.1 x)) s.1
  have hΦ : Continuous Φ := by
    refine continuous_finsetProd _ fun s _ => ?_
    rcases h : s.1 with p | B
    · simp only [Sum.elim_inl]
      exact (φ s).continuous.comp (continuous_apply s)
    · simp only [Sum.elim_inr]
      exact continuous_const
  have hΨ : Measurable Ψ := by
    refine Finset.measurable_fun_prod _ fun s _ => ?_
    rcases h : s.1 with p | B
    · simp only [Sum.elim_inl]
      exact measurable_const
    · simp only [Sum.elim_inr]
      exact (φ s).continuous.measurable.comp (hw.meas _ B.2.1)
  have hΨb : ∃ K, ∀ x, |Ψ x| ≤ K := by
    refine ⟨∏ s : I, max 1 ‖φ s‖, fun x => ?_⟩
    rw [Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun s _ => ?_
    rcases h : s.1 with p | B
    · simp
    · simp only [Sum.elim_inr]
      exact ((φ s).norm_coe_le_norm _).trans (le_max_right _ _)
  obtain ⟨K, hK⟩ := hΨb
  have hΨi : Integrable Ψ gI := Integrable.of_bound hΨ.aestronglyMeasurable K (ae_of_all _ hK)
  have hgm : Measurable fun x => g (w A x) := g.continuous.measurable.comp hwA
  have hgi : Integrable (fun x => g (w A x)) gI :=
    Integrable.of_bound hgm.aestronglyMeasurable ‖g‖ (ae_of_all _ fun x => g.norm_coe_le_norm _)
  have hΨg : Integrable (fun x => Ψ x * g (w A x)) gI :=
    Integrable.mul_bdd (c := ‖g‖) hΨi hgm.aestronglyMeasurable
      (ae_of_all _ fun x => g.norm_coe_le_norm _)
  have hsplit : ∀ {Ω₀ : Type} (ξ₀ : Ω₀ → ℕ → ℝ) (u₀ : ℝ≥0 → ℝ → Ω₀ → ℝ) (ω : Ω₀),
      ∏ s : I, φ s (limaX w ξ₀ u₀ t s ω) = Φ (fun i => u₀ (q i).1 (q i).2 ω) * Ψ (ξ₀ ω) := by
    intro Ω₀ ξ₀ u₀ ω
    simp only [Φ, Ψ]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    obtain ⟨s, hs⟩ := s
    rcases s with p | B <;> simp [limaX, q]
  have c1 := hcv I q Φ (fun x => Ψ x * g (w A x)) hΦ (hΨ.mul hgm) hΨg
  have c2 := (hcv I q Φ Ψ hΦ hΨ hΨi).mul_const (∫ x, g (w A x) ∂gI)
  have hn : ∀ n, ∫ ω, Φ (fun i => u n (q i).1 (q i).2 ω) * (Ψ (ξ n ω) * g (w A (ξ n ω))) ∂(P n) =
      (∫ ω, Φ (fun i => u n (q i).1 (q i).2 ω) * Ψ (ξ n ω) ∂(P n)) * ∫ x, g (w A x) ∂gI := by
    intro n
    have h := hA n
    have := h.prob
    have hwn := h.wn
    have hind := (hwn.2.2.2.2.2.2 t A hAa hAt).symm
    have hmX : ∀ s : LimaS t, Measurable[F n t] (limaX w (ξ n) (u n) t s) := by
      rintro (p | B)
      · exact (h.adapted p.1.1 p.1.2).mono ((F n).mono p.2) le_rfl
      · exact (hwn.2.2.2.2.2.1 t B.1 B.2.1 B.2.2).measurable
    have hmp : Measurable[F n t] fun ω => ∏ s : I, φ s (limaX w (ξ n) (u n) t s ω) :=
      Finset.measurable_fun_prod _ fun s _ => (φ s).continuous.measurable.comp (hmX s)
    have hif : IndepFun (fun ω => ∏ s : I, φ s (limaX w (ξ n) (u n) t s ω))
        (fun ω => g (w A (ξ n ω))) (P n) := by
      refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hind hmp.comap_le) ?_
      exact Measurable.comap_le (g.continuous.measurable.comp (comap_measurable _))
    have hprod := hif.integral_mul_eq_mul_integral
      (hmp.mono ((F n).le t) le_rfl).aestronglyMeasurable
      (hgm.comp h.xmeas).aestronglyMeasurable
    have e1 : ∫ x, g (w A x) ∂gI = ∫ ω, g (w A (ξ n ω)) ∂(P n) := by
      rw [← h.law, integral_map h.xmeas.aemeasurable]
      rw [h.law]
      exact hgm.aestronglyMeasurable
    rw [e1]
    simp only [← hsplit, ← mul_assoc]
    exact hprod
  have hu := tendsto_nhds_unique (c1.congr hn) c2
  have e1 : ∫ x, g (w A x) ∂gI = ∫ ω, g (w A (ξ' ω)) ∂P' := by
    rw [← hl', integral_map hξ'.aemeasurable]
    rw [hl']
    exact hgm.aestronglyMeasurable
  rw [e1] at hu
  simp only [← hsplit, ← mul_assoc] at hu
  convert hu using 1
  · simp [Finset.prod_apply]
  · simp [Finset.prod_apply]

private lemma lima_wn {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ} (hw : IsWN w) {Ω' : Type}
    [m' : MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ' : Ω' → ℕ → ℝ}
    {u' : ℝ≥0 → ℝ → Ω' → ℝ} (hξ' : Measurable ξ') (hl' : P'.map ξ' = gI)
    (hum : ∀ t x, Measurable (u' t x))
    (hi : ∀ (t : ℝ≥0) (A : Set (ℝ × ℝ)), IsAdmissible A → A ⊆ Ioi (t : ℝ) ×ˢ univ →
      Indep (MeasurableSpace.comap (fun ω => w A (ξ' ω)) inferInstance) (limaF hw hξ' hum t) P') :
    IsWhiteNoise (limaF hw hξ' hum) P' (fun A ω => w A (ξ' ω)) := by
  have hint : ∀ g : (ℕ → ℝ) → ℝ, AEStronglyMeasurable g gI → ∫ ω, g (ξ' ω) ∂P' = ∫ x, g x ∂gI := by
    intro g hg
    rw [← hl'] at hg ⊢
    exact (integral_map hξ'.aemeasurable hg).symm
  refine ⟨fun A hA => (hw.meas A hA).comp hξ', ⟨fun I => ⟨?_, ?_⟩⟩, fun A hA => ?_, fun A hA => ?_,
    fun A B hA hB => ⟨?_, ?_⟩, fun t A hA hAt => ?_, hi⟩
  · exact (measurable_pi_iff.2 fun i => (hw.meas _ i.1.2).comp hξ').aemeasurable
  · have h := (hw.gauss.hasGaussianLaw I).isGaussian_map
    rw [← hl', Measure.map_map (by exact measurable_pi_iff.2 fun i => hw.meas _ i.1.2) hξ'] at h
    exact h
  · have h := hw.memLp A hA
    rw [← hl'] at h
    exact h.comp_of_map hξ'.aemeasurable
  · rw [hint _ (hw.meas A hA).aestronglyMeasurable, hw.mean A hA]
  · have h := (hw.cov A B hA hB).1
    rw [← hl'] at h
    exact h.comp_measurable hξ'
  · rw [hint (fun x => w A x * w B x) (hw.cov A B hA hB).1.1, (hw.cov A B hA hB).2]
  · exact Measurable.stronglyMeasurable (limaF_meas hw hξ' hum t (Sum.inr ⟨A, hA, hAt⟩))

private abbrev LimaQ := ℚ≥0 × ℚ
private noncomputable def limaD {Ω : Type} (f : ℝ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) (ω : Ω)
    (q : LimaQ) : ℝ :=
  u (q.1 : ℝ≥0) (q.2 : ℝ) ω - ha ((q.1 : ℝ≥0) : ℝ) f q.2
private noncomputable def limaCl (z : ℝ) : ℝ := max 0 (min 1 z)
private lemma limaCl_mem (z : ℝ) : limaCl z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
private lemma limaCl_eq {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : limaCl z = z := by
  rw [limaCl, min_eq_right hz.2, max_eq_right hz.1]
private lemma limaCl_cont : Continuous limaCl := by unfold limaCl; fun_prop

/-- the weak limit of the discrete fields, and what is needed about it -/
private lemma lima_limit {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) {C : ℝ → ℝ} {r : ℕ → ℝ}
    {Ω : ℕ → Type} [mΩ : ∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {F : ∀ n, Filtration ℝ≥0 (mΩ n)} {ξ : ∀ n, Ω n → ℕ → ℝ} {u : ∀ n, ℝ≥0 → ℝ → Ω n → ℝ}
    (hA : ∀ n, Apx w f C (r n) (P n) (F n) (ξ n) (u n)) :
    ∃ (φ : ℕ → ℕ) (ν : Measure ((LimaQ → ℝ) × (ℕ → ℝ))), StrictMono φ ∧ IsProbabilityMeasure ν ∧
      ν.map Prod.snd = gI ∧ (∀ᵐ p ∂ν, ∀ q, |p.1 q| ≤ 1) ∧
      ∀ (Φ : (LimaQ → ℝ) → ℝ) (Ψ : (ℕ → ℝ) → ℝ), Continuous Φ → (∃ K, ∀ d, |Φ d| ≤ K) →
        Measurable Ψ → Integrable Ψ gI →
        Tendsto (fun n => ∫ ω, Φ (limaD f (u (φ n)) ω) * Ψ (ξ (φ n) ω) ∂(P (φ n))) atTop
          (𝓝 (∫ p, Φ p.1 * Ψ p.2 ∂ν)) := by
  have hDm : ∀ n, Measurable (limaD f (u n)) := fun n => measurable_pi_iff.2 fun q =>
    (((hA n).adapted _ _).mono ((F n).le _) le_rfl).sub_const _
  have hm : ∀ n, Measurable fun ω => (limaD f (u n) ω, ξ n ω) := fun n =>
    (hDm n).prodMk (hA n).xmeas
  obtain ⟨φ, ν, h1, h2, h3, h4, h5⟩ := stable (Q := LimaQ)
    (fun n => (P n).map fun ω => (limaD f (u n) ω, ξ n ω))
    (fun n => by
      have := (hA n).prob
      exact (Measure.isProbabilityMeasure_map_iff (hm n).aemeasurable).2 inferInstance)
    (fun n => by
      rw [Measure.map_map measurable_snd (hm n)]
      exact (hA n).law)
    (fun n => by
      have hms : MeasurableSet {p : (LimaQ → ℝ) × (ℕ → ℝ) | ∀ q, |p.1 q| ≤ 1} := by
        rw [ofPred_forall]
        exact MeasurableSet.iInter fun q => measurableSet_le (by fun_prop) measurable_const
      refine (ae_map_iff (hm n).aemeasurable hms).2 (ae_of_all _ fun ω q => ?_)
      have a1 := (hA n).mem q.1 q.2 ω
      have a2 := ha_mem (r := ((q.1 : ℝ≥0) : ℝ)) (NNReal.coe_nonneg _) hf.measurable hfm q.2
      simp only [limaD]
      exact abs_le.2 ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩)
  refine ⟨φ, ν, h1, h2, h3, h4, fun Φ Ψ hΦ hK hΨ hΨi => ?_⟩
  refine (h5 Φ Ψ hΦ hK hΨ hΨi).congr fun n => ?_
  refine integral_map (hm _).aemeasurable ?_
  exact ((hΦ.measurable.comp measurable_fst).mul (hΨ.comp measurable_snd)).aestronglyMeasurable

private theorem lima {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ} (hw : IsWN w) {f : ℝ → ℝ} (hf : Continuous f)
    (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (C : ℝ → ℝ) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (_hr0 : ∀ n, 0 ≤ r n) (Ω : ℕ → Type) [mΩ : ∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (F : ∀ n, Filtration ℝ≥0 (mΩ n)) (ξ : ∀ n, Ω n → ℕ → ℝ) (u : ∀ n, ℝ≥0 → ℝ → Ω n → ℝ)
    (hA : ∀ n, Apx w f C (r n) (P n) (F n) (ξ n) (u n)) :
    ∃ (φ : ℕ → ℕ) (Ω' : Type) (m' : MeasurableSpace Ω') (P' : Measure Ω') (F' : Filtration ℝ≥0 m')
      (ξ' : Ω' → ℕ → ℝ) (u' : ℝ≥0 → ℝ → Ω' → ℝ), StrictMono φ ∧ Apx w f C 0 P' F' ξ' u' ∧
      (∀ ω, Continuous fun p : ℝ≥0 × ℝ => u' p.1 p.2 ω) ∧
      ∀ (N : ℕ) (q : Fin N → ℝ≥0 × ℝ) (Φ : (Fin N → ℝ) → ℝ) (Ψ : (ℕ → ℝ) → ℝ), Continuous Φ →
        Measurable Ψ → Integrable Ψ gI →
        Tendsto (fun n => ∫ ω, Φ (fun i => u (φ n) (q i).1 (q i).2 ω) * Ψ (ξ (φ n) ω) ∂(P (φ n)))
          atTop (𝓝 (∫ ω, Φ (fun i => u' (q i).1 (q i).2 ω) * Ψ (ξ' ω) ∂P')) := by
  obtain ⟨φ, ν, hφ, hν, hνs, hνb, hlim⟩ := lima_limit hf hfm hA
  have hr' : Tendsto (fun n => r (φ n)) atTop (𝓝 0) := hr.comp hφ.tendsto_atTop
  have hgp : IsProbabilityMeasure gI := by
    rw [← hνs]
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hham : ∀ (t : ℝ≥0) x, ha t f x ∈ Icc (0 : ℝ) 1 := fun t x => ha_mem t.2 hf.measurable hfm x
  have hhac : Continuous fun p : ℝ≥0 × ℝ => ha p.1 f p.2 :=
    (ha_cont hf hfm).comp_continuous (f := fun p : ℝ≥0 × ℝ => ((p.1 : ℝ), p.2)) (by fun_prop)
      fun p => ⟨p.1.2, mem_univ _⟩
  -- closed constraints pass to the limit
  have hzero : ∀ Φ : (LimaQ → ℝ) → ℝ, Continuous Φ → (∀ d, 0 ≤ Φ d) →
      (∀ n ω, Φ (limaD f (u n) ω) = 0) → ∀ᵐ p ∂ν, Φ p.1 = 0 := by
    intro Φ hΦ h0 hz
    have h := hlim (fun d => min 1 (Φ d)) (fun _ => 1) (continuous_const.min hΦ)
      ⟨1, fun d => by
        rw [abs_of_nonneg (le_min zero_le_one (h0 d))]
        exact min_le_left _ _⟩ measurable_const (integrable_const _)
    simp only [hz, mul_one] at h
    have h' : ∫ p, min 1 (Φ p.1) ∂ν = 0 := by
      refine tendsto_nhds_unique h ?_
      simp
    have hi : Integrable (fun p : (LimaQ → ℝ) × (ℕ → ℝ) => min 1 (Φ p.1)) ν := by
      refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun p => ?_)
      · exact ((continuous_const.min hΦ).measurable.comp measurable_fst).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (h0 _))]
        exact min_le_left _ _
    have := (integral_eq_zero_iff_of_nonneg (fun p => le_min zero_le_one (h0 _)) hi).1 h'
    filter_upwards [this] with p hp
    simp only [Pi.zero_apply] at hp
    rcases min_choice 1 (Φ p.1) with h | h
    · rw [h] at hp
      norm_num at hp
    · rwa [h] at hp
  have hz1 : ∀ᵐ p ∂ν, ∀ q : LimaQ, ha ((q.1 : ℝ≥0) : ℝ) f q.2 + p.1 q ∈ Icc (0 : ℝ) 1 := by
    refine ae_all_iff.2 fun q => ?_
    have := hzero (fun d => |ha ((q.1 : ℝ≥0) : ℝ) f q.2 + d q -
      limaCl (ha ((q.1 : ℝ≥0) : ℝ) f q.2 + d q)|)
      (by have := limaCl_cont; fun_prop) (fun d => abs_nonneg _) fun n ω => by
        have := (hA n).mem q.1 q.2 ω
        simp only [limaD, add_sub_cancel]
        rw [limaCl_eq this, sub_self, abs_zero]
    filter_upwards [this] with p hp
    rw [abs_eq_zero, sub_eq_zero] at hp
    rw [hp]
    exact limaCl_mem _
  have hz2 : ∀ᵐ p ∂ν, ∀ q : LimaQ, q.1 = 0 → p.1 q = 0 := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : q.1 = 0
    · have := hzero (fun d => |d q|) (by fun_prop) (fun d => abs_nonneg _) fun n ω => by
        have := (hA n).init q.2 ω
        simp [limaD, hq, this, ha]
      filter_upwards [this] with p hp _
      exact abs_eq_zero.1 hp
    · exact ae_of_all _ fun p h => absurd h hq
  -- Kolmogorov
  obtain ⟨D, hDc, hDm, hDe⟩ := kol ν (fun q p => p.1 q) (fun q => by fun_prop) hνb C (by
    intro T q q' hq hq'
    have h := hlim (fun d => (max (-2) (min 2 (d q - d q'))) ^ 16) (fun _ => 1) (by fun_prop)
      ⟨2 ^ 16, fun d => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨le_max_left _ _,
          max_le (by norm_num) (min_le_left _ _)⟩) 16⟩ measurable_const (integrable_const _)
    simp only [mul_one] at h
    have hcl : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → max (-2) (min 2 (a - b)) = a - b := by
      intro a b h1 h2
      rw [abs_le] at h1 h2
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    have e : ∫ p, (max (-2) (min 2 (p.1 q - p.1 q'))) ^ 16 ∂ν = ∫ p, (p.1 q - p.1 q') ^ 16 ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hνb] with p hp
      rw [hcl _ _ (hp q) (hp q')]
    rw [e] at h
    have h2 := ((hr'.const_add (Real.sqrt |(q.1 : ℝ) - q'.1| + |(q.2 : ℝ) - q'.2|)).pow
      8).const_mul (C T)
    rw [add_zero] at h2
    refine le_of_tendsto_of_tendsto' h h2 fun n => ?_
    have h3 := (hA (φ n)).mod T q.1 q'.1 q.2 q'.2 (by exact_mod_cast hq) (by exact_mod_cast hq')
    refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
    · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      have hb : ∀ q : LimaQ, |limaD f (u (φ n)) ω q| ≤ 1 := fun q => by
        have a1 := (hA (φ n)).mem q.1 q.2 ω
        have a2 := hham q.1 q.2
        simp only [limaD]
        exact abs_le.2 ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩
      simp only
      rw [hcl _ _ (hb q) (hb q')]
      rfl
    · rfl)
  -- the good set
  let G : Set ((LimaQ → ℝ) × (ℕ → ℝ)) := {p | ∀ q : LimaQ,
    (ha ((q.1 : ℝ≥0) : ℝ) f q.2 + D q.1 q.2 p ∈ Icc (0 : ℝ) 1) ∧ (q.1 = 0 → D q.1 q.2 p = 0)}
  have hGm : MeasurableSet G := by
    simp only [G, ofPred_forall, ofPred_and]
    refine MeasurableSet.iInter fun q => MeasurableSet.inter ?_ (MeasurableSet.iInter fun _ => ?_)
    · exact ((hDm _ _).const_add _) measurableSet_Icc
    · exact (hDm _ _) (measurableSet_singleton 0)
  have hDe' : ∀ᵐ p ∂ν, ∀ q : LimaQ, D q.1 q.2 p = p.1 q := ae_all_iff.2 hDe
  have hGa : ∀ᵐ p ∂ν, p ∈ G := by
    filter_upwards [hDe', hz1, hz2] with p h1 h2 h3 q
    rw [h1 q]
    exact ⟨h2 q, h3 q⟩
  classical
  let u' : ℝ≥0 → ℝ → ((LimaQ → ℝ) × (ℕ → ℝ)) → ℝ := fun t x p =>
    ha t f x + if p ∈ G then D t x p else 0
  have hum : ∀ t x, Measurable (u' t x) := fun t x =>
    (Measurable.ite hGm (hDm t x) measurable_const).const_add _
  have huc : ∀ p, Continuous fun z : ℝ≥0 × ℝ => u' z.1 z.2 p := by
    intro p
    refine hhac.add ?_
    by_cases hp : p ∈ G
    · simpa only [hp, ite_true] using hDc p
    · simpa only [hp, ite_false] using continuous_const
  have hu1 : ∀ t x p, u' t x p ∈ Icc (0 : ℝ) 1 := by
    intro t x p
    by_cases hp : p ∈ G
    · obtain ⟨v, -, hv⟩ := lima_ratseq (t, x)
      refine isClosed_Icc.mem_of_tendsto (((huc p).tendsto (t, x)).comp hv)
        (Eventually.of_forall fun k => ?_)
      simpa only [Function.comp, u', hp, ite_true] using (hp (v k)).1
    · simpa only [u', hp, ite_false, add_zero] using hham t x
  have hu0 : ∀ x p, u' 0 x p = f x := by
    intro x p
    have h0 : ha ((0 : ℝ≥0) : ℝ) f x = f x := by simp [ha]
    by_cases hp : p ∈ G
    · obtain ⟨v, hv1, hv⟩ := lima_ratseq (0, x)
      have h1 := ((hDc p).tendsto (0, x)).comp hv
      have h2 : D 0 x p = 0 := by
        refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k => ?_)
        have h3 : (v k).1 = 0 := by
          have := hv1 k
          simp only [NNReal.coe_zero] at this
          have h4 : ((v k).1 : ℝ≥0) = 0 := by
            exact_mod_cast le_antisymm this (NNReal.coe_nonneg _)
          exact_mod_cast h4
        exact ((hp (v k)).2 h3).symm
      simp only [u', hp, ite_true, h2, add_zero, h0]
    · simp only [u', hp, ite_false, add_zero, h0]
  have hrat : ∀ (ι : Type) [Fintype ι] (v : ι → ℚ≥0 × ℚ), lima_Cv (fun n => P (φ n))
      (fun n => ξ (φ n)) (fun n => u (φ n)) ν Prod.snd u'
      (fun i => (((v i).1 : ℝ≥0), ((v i).2 : ℝ))) := by
    intro ι _ v Φ Ψ hΦ hΨ hΨi
    obtain ⟨K, hK0, hK, -⟩ := lima_modulus hΦ
    have h := hlim (fun d => Φ fun i => limaCl (ha (((v i).1 : ℝ≥0) : ℝ) f (v i).2 + d (v i))) Ψ
      (hΦ.comp (continuous_pi fun i => limaCl_cont.comp (by fun_prop)))
      ⟨K, fun d => hK _ fun i => limaCl_mem _⟩ hΨ hΨi
    have e : ∫ p, Φ (fun i => limaCl (ha (((v i).1 : ℝ≥0) : ℝ) f (v i).2 + p.1 (v i))) * Ψ p.2 ∂ν =
        ∫ p, Φ (fun i => u' (v i).1 (v i).2 p) * Ψ p.2 ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hDe', hz1, hGa] with p h1 h2 h3
      simp only [u', h3, ite_true, h1, limaCl_eq (h2 _)]
    rw [e] at h
    refine h.congr fun n => ?_
    simp only [limaD, add_sub_cancel, limaCl_eq ((hA (φ n)).mem _ _ _)]
  have hcv : ∀ (ι : Type) [Fintype ι] (q : ι → ℝ≥0 × ℝ), lima_Cv (fun n => P (φ n))
      (fun n => ξ (φ n)) (fun n => u (φ n)) ν Prod.snd u' q := fun ι _ q =>
    lima_conv hf hfm hr' (fun n => hA (φ n)) measurable_snd hνs hum hu1 huc (hrat ι) q
  refine ⟨φ, _, inferInstance, ν, limaF hw measurable_snd hum, Prod.snd, u', hφ, ?_, huc,
    fun N q => hcv (Fin N) q⟩
  refine ⟨hν, measurable_snd, hνs, lima_wn hw measurable_snd hνs hum fun t A h1 h2 =>
    lima_indep hw (fun n => hA (φ n)) measurable_snd hνs hum hcv t A h1 h2, field_meas hum huc,
    fun t x => limaF_meas hw measurable_snd hum t (Sum.inl ⟨(t, x), le_rfl⟩), hu1, hu0, ?_⟩
  intro T t t' x x' ht ht'
  have h := hcv (Fin 2) ![(t, x), (t', x')] (fun a => ((a 0 - ha t f x) - (a 1 - ha t' f x')) ^ 16)
    (fun _ => 1) (by fun_prop) measurable_const (integrable_const _)
  simp only [mul_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have h2 := (((hr'.const_add (Real.sqrt |(t : ℝ) - t'| + |x - x'|)).pow 8).const_mul (C T))
  exact le_of_tendsto_of_tendsto' h h2 fun n => (hA (φ n)).mod T t t' x x' ht ht'

/-! ### The limit equation -/

private lemma limb_nc : Continuous wfNoise := by
  unfold wfNoise; fun_prop
private lemma limb_nb {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : |wfNoise z| ≤ 1 := by
  unfold wfNoise
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.mpr (by nlinarith [hz.1, hz.2])
/-- the elementary integrand built from the discretisation -/
private noncomputable def limb_E {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {u : ℝ≥0 → ℝ → Ω → ℝ} (hu : ∀ t x, Measurable[F t] (u t x))
    (hm : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1) {N : ℕ} (q : Fin N → ℝ≥0 × ℝ) (s' : Fin N → ℝ≥0)
    (y' c : Fin N → ℝ) (hle : ∀ j, (q j).1 ≤ s' j) : WalshElementary F where
  n := N
  start := fun l => (q l).1
  stop := s'
  le := hle
  spatial := fun l => Ioc (q l).2 (y' l)
  spatialMeas := fun _ => measurableSet_Ioc
  spatialFin := fun _ => measure_Ioc_lt_top
  coeff := fun l ω => c l * wfNoise (u (q l).1 (q l).2 ω)
  coeffMeas := fun l =>
    (Measurable.const_mul (limb_nc.measurable.comp (hu (q l).1 (q l).2)) (c l)).stronglyMeasurable
  coeffBdd := fun l => ⟨|c l|, fun ω => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (limb_nb (hm _ _ _))⟩
private lemma limb_three {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {a b c : Ω → ℝ}
    (ha : MemLp a 2 P) (hb : MemLp b 2 P) (hc : MemLp c 2 P) :
    ∫ ω, (a ω + b ω + c ω) ^ 2 ∂P ≤
      3 * ((∫ ω, a ω ^ 2 ∂P) + (∫ ω, b ω ^ 2 ∂P) + ∫ ω, c ω ^ 2 ∂P) := by
  have h := integral_mono (μ := P) (((ha.add hb).add hc).integrable_sq)
    (((ha.integrable_sq.add hb.integrable_sq).add hc.integrable_sq).const_mul 3)
    (fun ω => by
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (a ω - b ω), sq_nonneg (b ω - c ω), sq_nonneg (a ω - c ω)])
  rw [integral_const_mul] at h
  have e := integral_add (ha.integrable_sq.add hb.integrable_sq) hc.integrable_sq
  have e' := integral_add ha.integrable_sq hb.integrable_sq
  simp only [Pi.add_apply] at h e e'
  rwa [e, e'] at h
private lemma limb_int {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → ℕ → ℝ}
    (hξ : Measurable ξ) (hlaw : P.map ξ = gI) {N : ℕ} (v : Fin N → Ω → ℝ)
    (hv : ∀ i, Measurable (v i)) (hv1 : ∀ i ω, v i ω ∈ Icc (0 : ℝ) 1) {Φ : (Fin N → ℝ) → ℝ}
    (hΦ : Continuous Φ) {Ψ : (ℕ → ℝ) → ℝ} (hΨ : Integrable Ψ gI) :
    Integrable (fun ω => Φ (fun i => v i ω) * Ψ (ξ ω)) P := by
  obtain ⟨K, hK⟩ := (isCompact_univ_pi (fun _ : Fin N => isCompact_Icc (a := (0 : ℝ)) (b := 1))
    ).exists_bound_of_continuousOn hΦ.continuousOn
  have h1 : Integrable (fun ω => Ψ (ξ ω)) P := by
    rw [← hlaw] at hΨ
    exact hΨ.comp_measurable hξ
  exact h1.bdd_mul (c := K) (hΦ.measurable.comp (measurable_pi_iff.mpr hv)).aestronglyMeasurable
    (ae_of_all _ fun ω => hK _ (fun i _ => hv1 i ω))
private lemma limb_exp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → ℕ → ℝ}
    (hξ : Measurable ξ) (hlaw : P.map ξ = gI) {N : ℕ} (v : Fin N → Ω → ℝ)
    (hv : ∀ i, Measurable (v i)) (hv1 : ∀ i ω, v i ω ∈ Icc (0 : ℝ) 1) {ι : Type} [Fintype ι]
    {Φ : ι → (Fin N → ℝ) → ℝ} (hΦ : ∀ i, Continuous (Φ i)) {Ψ : ι → (ℕ → ℝ) → ℝ}
    (hΨ : ∀ i, MemLp (Ψ i) 2 gI) :
    ∫ ω, (∑ i, Φ i (fun l => v l ω) * Ψ i (ξ ω)) ^ 2 ∂P =
      ∑ i, ∑ j, ∫ ω, (Φ i (fun l => v l ω) * Φ j (fun l => v l ω)) *
        (Ψ i (ξ ω) * Ψ j (ξ ω)) ∂P := by
  have hI : ∀ i j, Integrable (fun ω => (Φ i (fun l => v l ω) * Φ j (fun l => v l ω)) *
      (Ψ i (ξ ω) * Ψ j (ξ ω))) P := fun i j =>
    limb_int hξ hlaw v hv hv1 (Φ := fun z => Φ i z * Φ j z) ((hΦ i).mul (hΦ j))
      (Ψ := fun z => Ψ i z * Ψ j z) ((hΨ i).integrable_mul (hΨ j))
  simp_rw [← integral_finsetSum _ (fun j _ => hI _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
private lemma limb_hkint (t : ℝ≥0) (x : ℝ) : Integrable
    (fun p : ℝ × ℝ => heatKernel ((t : ℝ) - p.1) (x - p.2))
      (volume.restrict (Ioc (0 : ℝ) t ×ˢ univ)) := by
  have hm : Measurable (fun p : ℝ × ℝ => heatKernel ((t : ℝ) - p.1) (x - p.2)) :=
    hk_meas.comp ((measurable_const.sub measurable_fst).prodMk
      (measurable_const.sub measurable_snd))
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun s => hk_integrable (t - s) x, ?_⟩
  refine Integrable.of_bound (C := 1)
    (hm.norm.stronglyMeasurable.integral_prod_right).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs => ?_)
  simp only [Real.norm_of_nonneg (hk_nonneg _ _)]
  rcases eq_or_lt_of_le hs.2 with h | h
  · simp [h, heatKernel]
  · rw [hk_integral (sub_pos.mpr h)]; simp
private lemma limb_B {B : ℝ → ℝ} {β : ℕ → ℝ → ℝ} {Cb : ℝ}
    (hβb : ∀ j, ∀ z ∈ Icc (0 : ℝ) 1, |β j z| ≤ Cb)
    (hβB : ∀ z ∈ Icc (0 : ℝ) 1, Tendsto (fun j => β j z) atTop (𝓝 (B z))) :
    ∀ z ∈ Icc (0 : ℝ) 1, |B z| ≤ Cb := fun z hz =>
  le_of_tendsto (hβB z hz).abs (Eventually.of_forall fun j => hβb j z hz)
section
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {u : ℝ≥0 → ℝ → Ω → ℝ}
private lemma limb_um (hu : Measurable (fun p : (ℝ≥0 × ℝ) × Ω => u p.1.1 p.1.2 p.2)) :
    Measurable (fun p : (ℝ × ℝ) × Ω => u p.1.1.toNNReal p.1.2 p.2) :=
  hu.comp (((measurable_real_toNNReal.comp (measurable_fst.comp measurable_fst)).prodMk
    (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
private lemma limb_drm (hu : Measurable (fun p : (ℝ≥0 × ℝ) × Ω => u p.1.1 p.1.2 p.2))
    {B : ℝ → ℝ} (hB : Measurable B) (t : ℝ≥0) (x : ℝ) : Measurable (dr B u t x) := by
  have hm : Measurable (fun p : Ω × (ℝ × ℝ) => heatKernel ((t : ℝ) - p.2.1) (x - p.2.2) *
      B (u p.2.1.toNNReal p.2.2 p.1)) :=
    (hk_meas.comp ((measurable_const.sub (measurable_fst.comp measurable_snd)).prodMk
      (measurable_const.sub (measurable_snd.comp measurable_snd)))).mul
      (hB.comp ((limb_um hu).comp measurable_swap))
  exact (hm.stronglyMeasurable.integral_prod_right).measurable
omit mΩ in
private lemma limb_drb (hm : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1) {B : ℝ → ℝ} {Cb : ℝ}
    (hb : ∀ z ∈ Icc (0 : ℝ) 1, |B z| ≤ Cb) (t : ℝ≥0) (x : ℝ) (ω : Ω) : |dr B u t x ω| ≤
      ∫ p in Ioc (0 : ℝ) t ×ˢ univ, heatKernel ((t : ℝ) - p.1) (x - p.2) * Cb := by
  unfold dr
  refine norm_integral_le_of_norm_le (f := fun p : ℝ × ℝ => heatKernel ((t : ℝ) - p.1) (x - p.2) *
    B (u p.1.toNNReal p.2 ω)) ((limb_hkint t x).mul_const Cb) (ae_of_all _ fun p => ?_)
  rw [norm_mul, Real.norm_of_nonneg (hk_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (hb _ (hm _ _ _)) (hk_nonneg _ _)
private lemma limb_drL [IsProbabilityMeasure P]
    (hu : Measurable (fun p : (ℝ≥0 × ℝ) × Ω => u p.1.1 p.1.2 p.2))
    (hm : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1) {B : ℝ → ℝ} {Cb : ℝ} (hB : Measurable B)
    (hb : ∀ z ∈ Icc (0 : ℝ) 1, |B z| ≤ Cb) (t : ℝ≥0) (x : ℝ) : MemLp (dr B u t x) 2 P :=
  MemLp.of_bound (limb_drm hu hB t x).aestronglyMeasurable _ (ae_of_all _ (limb_drb hm hb t x))
private lemma limb_dr [IsProbabilityMeasure P]
    (hu : Measurable (fun p : (ℝ≥0 × ℝ) × Ω => u p.1.1 p.1.2 p.2))
    (hm : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1) {B : ℝ → ℝ} {β : ℕ → ℝ → ℝ} {Cb : ℝ}
    (hB : Measurable B) (hβ : ∀ j, Measurable (β j)) (hβb : ∀ j, ∀ z ∈ Icc (0 : ℝ) 1, |β j z| ≤ Cb)
    (hβB : ∀ z ∈ Icc (0 : ℝ) 1, Tendsto (fun j => β j z) atTop (𝓝 (B z))) (t : ℝ≥0) (x : ℝ) :
    Tendsto (fun j => ∫ ω, (dr B u t x ω - dr (β j) u t x ω) ^ 2 ∂P) atTop (𝓝 0) := by
  set K := ∫ p in Ioc (0 : ℝ) t ×ˢ univ, heatKernel ((t : ℝ) - p.1) (x - p.2) * Cb with hK
  have h1 : ∀ ω, Tendsto (fun j => dr (β j) u t x ω) atTop (𝓝 (dr B u t x ω)) := fun ω => by
    refine tendsto_integral_of_dominated_convergence
      (fun p => heatKernel ((t : ℝ) - p.1) (x - p.2) * Cb) (fun j => ?_)
      ((limb_hkint t x).mul_const Cb) (fun j => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · exact ((hk_meas.comp ((measurable_const.sub measurable_fst).prodMk
        (measurable_const.sub measurable_snd))).mul ((hβ j).comp ((limb_um hu).comp
          (measurable_id.prodMk measurable_const)))).aestronglyMeasurable
    · rw [norm_mul, Real.norm_of_nonneg (hk_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (hβb j _ (hm _ _ _)) (hk_nonneg _ _)
    · exact (hβB _ (hm _ _ _)).const_mul _
  have h2 := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun j ω => (dr B u t x ω - dr (β j) u t x ω) ^ 2) (f := fun _ => 0)
    (fun _ => (2 * K) ^ 2)
    (fun j =>
      (((limb_drm hu hB t x).sub (limb_drm hu (hβ j) t x)).pow_const 2).aestronglyMeasurable)
    (integrable_const _) (fun j => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · simpa using h2
  · have a := limb_drb hm (limb_B hβb hβB) t x ω
    have b := limb_drb hm (hβb j) t x ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine sq_le_sq' ?_ ?_ <;> linarith [abs_le.mp a, abs_le.mp b, (abs_le.mp a).1,
      (abs_le.mp a).2, (abs_le.mp b).1, (abs_le.mp b).2]
  · simpa using ((tendsto_const_nhds (x := dr B u t x ω)).sub (h1 ω)).pow 2
private lemma limb_nm (hu : Measurable (fun p : (ℝ≥0 × ℝ) × Ω => u p.1.1 p.1.2 p.2))
    (t : ℝ≥0) (x : ℝ) : Measurable (fun p : Ω × (ℝ × ℝ) => noiseIntegrand u t x p.2 p.1) := by
  unfold noiseIntegrand
  refine Measurable.mul ((measurable_const.indicator measurableSet_Ioc).comp
    (measurable_fst.comp measurable_snd)) (Measurable.mul ?_ ?_)
  · exact hk_meas.comp ((measurable_const.sub (measurable_fst.comp measurable_snd)).prodMk
      (measurable_const.sub (measurable_snd.comp measurable_snd)))
  · exact limb_nc.measurable.comp ((limb_um hu).comp measurable_swap)
/-- isometry and triangle inequality for two elementary integrands near the noise integrand -/
private lemma limb_iso [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {W : Set (ℝ × ℝ) → Ω → ℝ}
    (hW : IsWhiteNoise F P W) (hu : Measurable (fun p : (ℝ≥0 × ℝ) × Ω => u p.1.1 p.1.2 p.2))
    (t : ℝ≥0) (x : ℝ) (E E' : WalshElementary F) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∫⁻ ω, ∫⁻ p, ENNReal.ofReal ((E.toProcess p ω - noiseIntegrand u t x p ω) ^ 2) ∂volume ∂P ≤
      ENNReal.ofReal δ)
    (h' : ∫⁻ ω, ∫⁻ p, ENNReal.ofReal ((E'.toProcess p ω - noiseIntegrand u t x p ω) ^ 2)
      ∂volume ∂P ≤ ENNReal.ofReal δ) :
    ∫ ω, (E.integral W ω - E'.integral W ω) ^ 2 ∂P ≤ 4 * δ := by
  have hm : ∀ E : WalshElementary F, Measurable (fun p : Ω × (ℝ × ℝ) =>
      ENNReal.ofReal ((E.toProcess p.2 p.1 - noiseIntegrand u t x p.2 p.1) ^ 2)) := fun E =>
    ((((elem_meas E).comp measurable_swap).sub (limb_nm hu t x)).pow_const 2).ennreal_ofReal
  have h1 : ∫⁻ ω, ENNReal.ofReal ((E.integral W ω - E'.integral W ω) ^ 2) ∂P ≤
      ENNReal.ofReal (4 * δ) := by
    rw [(elem_isometry hW E E').2]
    calc _ ≤ ∫⁻ ω, ∫⁻ p, 2 * (ENNReal.ofReal ((E.toProcess p ω - noiseIntegrand u t x p ω) ^ 2) +
          ENNReal.ofReal ((E'.toProcess p ω - noiseIntegrand u t x p ω) ^ 2)) ∂volume ∂P := by
          refine lintegral_mono fun ω => lintegral_mono fun p => ?_
          rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [sq_nonneg ((E.toProcess p ω - noiseIntegrand u t x p ω) +
            (E'.toProcess p ω - noiseIntegrand u t x p ω))]
      _ = 2 * ((∫⁻ ω, ∫⁻ p, ENNReal.ofReal ((E.toProcess p ω - noiseIntegrand u t x p ω) ^ 2)
            ∂volume ∂P) + ∫⁻ ω, ∫⁻ p, ENNReal.ofReal ((E'.toProcess p ω -
              noiseIntegrand u t x p ω) ^ 2) ∂volume ∂P) := by
          have a := (hm E).lintegral_prod_right' (ν := volume)
          have a' := (hm E').lintegral_prod_right' (ν := volume)
          simp only at a a'
          rw [← lintegral_add_left a]
          refine Eq.trans (lintegral_congr fun ω => ?_) (lintegral_const_mul 2 (a.add a'))
          have b := (hm E).comp (measurable_prodMk_left (x := ω))
          have b' := (hm E').comp (measurable_prodMk_left (x := ω))
          simp only [Function.comp_def] at b b'
          rw [← lintegral_add_left b]
          exact lintegral_const_mul 2 (b.add b')
      _ ≤ 2 * (ENNReal.ofReal δ + ENNReal.ofReal δ) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_add hδ hδ, ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  have h2 := ofReal_integral_eq_lintegral_ofReal (μ := P)
    (((elem_memLp hW E).sub (elem_memLp hW E')).integrable_sq) (ae_of_all _ fun _ => sq_nonneg _)
  simp only [Pi.sub_apply] at h2
  rw [← h2] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
end
/-- convergence of the second moment of a finite sum of products -/
private lemma limb_lim {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ} {f : ℝ → ℝ} {C : ℝ → ℝ} {r : ℕ → ℝ}
    {Ω : ℕ → Type} [mΩ : ∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {F : ∀ n, Filtration ℝ≥0 (mΩ n)} {ξ : ∀ n, Ω n → ℕ → ℝ} {u : ∀ n, ℝ≥0 → ℝ → Ω n → ℝ}
    {φ : ℕ → ℕ} {Ω' : Type} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {F' : Filtration ℝ≥0 m'} {ξ' : Ω' → ℕ → ℝ} {u' : ℝ≥0 → ℝ → Ω' → ℝ}
    (hlim : ∀ (N : ℕ) (q : Fin N → ℝ≥0 × ℝ) (Φ : (Fin N → ℝ) → ℝ) (Ψ : (ℕ → ℝ) → ℝ), Continuous Φ →
        Measurable Ψ → Integrable Ψ gI →
        Tendsto (fun n => ∫ ω, Φ (fun i => u (φ n) (q i).1 (q i).2 ω) * Ψ (ξ (φ n) ω) ∂(P (φ n)))
          atTop (𝓝 (∫ ω, Φ (fun i => u' (q i).1 (q i).2 ω) * Ψ (ξ' ω) ∂P')))
    (hA : ∀ n, Apx w f C (r n) (P n) (F n) (ξ n) (u n)) (hA' : Apx w f C 0 P' F' ξ' u')
    {N : ℕ} (q : Fin N → ℝ≥0 × ℝ) {ι : Type} [Fintype ι]
    {Φ : ι → (Fin N → ℝ) → ℝ} {Ψ : ι → (ℕ → ℝ) → ℝ} (hΦ : ∀ i, Continuous (Φ i))
    (hΨm : ∀ i, Measurable (Ψ i)) (hΨ : ∀ i, MemLp (Ψ i) 2 gI) :
    Tendsto (fun n => ∫ ω, (∑ i, Φ i (fun l => u (φ n) (q l).1 (q l).2 ω) *
      Ψ i (ξ (φ n) ω)) ^ 2 ∂(P (φ n))) atTop
      (𝓝 (∫ ω, (∑ i, Φ i (fun l => u' (q l).1 (q l).2 ω) * Ψ i (ξ' ω)) ^ 2 ∂P')) := by
  rw [limb_exp hA'.xmeas hA'.law (fun l => u' (q l).1 (q l).2)
    (fun l => hA'.meas.comp (measurable_prodMk_left (x := q l))) (fun l ω => hA'.mem _ _ ω) hΦ hΨ]
  simp_rw [fun n => limb_exp (hA (φ n)).xmeas (hA (φ n)).law (fun l => u (φ n) (q l).1 (q l).2)
    (fun l => (hA (φ n)).meas.comp (measurable_prodMk_left (x := q l)))
    (fun l ω => (hA (φ n)).mem _ _ ω) hΦ hΨ]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    hlim N q (fun z => Φ i z * Φ j z) (fun z => Ψ i z * Ψ j z) ((hΦ i).mul (hΦ j))
      ((hΨm i).mul (hΨm j)) ((hΨ i).integrable_mul (hΨ j))
section
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {u : ℝ≥0 → ℝ → Ω → ℝ}
private lemma limb_uL (hu : Measurable (fun p : (ℝ≥0 × ℝ) × Ω => u p.1.1 p.1.2 p.2))
    (hm : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1) (t : ℝ≥0) (x : ℝ) : MemLp (u t x) 2 P :=
  MemLp.of_bound (hu.comp (measurable_prodMk_left (x := (t, x)))).aestronglyMeasurable 1
    (ae_of_all _ fun ω => abs_le.mpr ⟨by linarith [(hm t x ω).1], (hm t x ω).2⟩)
private lemma limb_SL (hu : Measurable (fun p : (ℝ≥0 × ℝ) × Ω => u p.1.1 p.1.2 p.2))
    (hm : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1) {β : ℝ → ℝ} {Cb : ℝ} (hβ : Measurable β)
    (hb : ∀ z ∈ Icc (0 : ℝ) 1, |β z| ≤ Cb) {N : ℕ} (q : Fin N → ℝ≥0 × ℝ) (e : Fin N → ℝ) :
    MemLp (fun ω => ∑ l, e l * β (u (q l).1 (q l).2 ω)) 2 P :=
  memLp_finsetSum (μ := P) (f := fun l ω => e l * β (u (q l).1 (q l).2 ω)) _ fun l _ => by
    have h1 : Measurable (u (q l).1 (q l).2) :=
      hu.comp (measurable_prodMk_left (x := ((q l).1, (q l).2)))
    have h2 : MemLp (fun ω => β (u (q l).1 (q l).2 ω)) 2 P :=
      MemLp.of_bound (hβ.comp h1).aestronglyMeasurable Cb (ae_of_all _ fun ω => hb _ (hm _ _ ω))
    exact h2.const_mul (e l)
end
/-- the error functional as a finite sum of products -/
private lemma limb_fin {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {u : ℝ≥0 → ℝ → Ω → ℝ} (hu : ∀ t x, Measurable[F t] (u t x))
    (hm : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1) {N : ℕ} (q : Fin N → ℝ≥0 × ℝ) (s' : Fin N → ℝ≥0)
    (y' c e : Fin N → ℝ) (hle : ∀ j, (q j).1 ≤ s' j) (w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ)
    (ξ : Ω → ℕ → ℝ) (β : ℝ → ℝ) (t : ℝ≥0) (x h : ℝ) (ω : Ω) :
    (∑ i : Option (Fin N), (i.elim (-(u t x ω - h - ∑ l, e l * β (u (q l).1 (q l).2 ω)))
        (fun l => c l * wfNoise (u (q l).1 (q l).2 ω))) *
      (i.elim 1 (fun l => w (Ioc ((q l).1 : ℝ) (s' l) ×ˢ Ioc (q l).2 (y' l)) (ξ ω)))) =
    (limb_E hu hm q s' y' c hle).integral (fun A ω => w A (ξ ω)) ω -
      (u t x ω - h - ∑ l, e l * β (u (q l).1 (q l).2 ω)) := by
  have h : (limb_E hu hm q s' y' c hle).integral (fun A ω => w A (ξ ω)) ω =
      ∑ l, c l * wfNoise (u (q l).1 (q l).2 ω) *
        w (Ioc ((q l).1 : ℝ) (s' l) ×ˢ Ioc (q l).2 (y' l)) (ξ ω) := rfl
  rw [Fintype.sum_option, h]
  simp only [Option.elim]
  rw [mul_one, neg_add_eq_sub]
private lemma limb_hL {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ} (hw : IsWN w) {f : ℝ → ℝ} {C : ℝ → ℝ}
    {r : ℕ → ℝ} {Ω : ℕ → Type} [mΩ : ∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {F : ∀ n, Filtration ℝ≥0 (mΩ n)} {ξ : ∀ n, Ω n → ℕ → ℝ} {u : ∀ n, ℝ≥0 → ℝ → Ω n → ℝ}
    {φ : ℕ → ℕ} {Ω' : Type} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {F' : Filtration ℝ≥0 m'} {ξ' : Ω' → ℕ → ℝ} {u' : ℝ≥0 → ℝ → Ω' → ℝ}
    (hA : ∀ n, Apx w f C (r n) (P n) (F n) (ξ n) (u n)) (hA' : Apx w f C 0 P' F' ξ' u')
    (hlim : ∀ (N : ℕ) (q : Fin N → ℝ≥0 × ℝ) (Φ : (Fin N → ℝ) → ℝ) (Ψ : (ℕ → ℝ) → ℝ), Continuous Φ →
        Measurable Ψ → Integrable Ψ gI →
        Tendsto (fun n => ∫ ω, Φ (fun i => u (φ n) (q i).1 (q i).2 ω) * Ψ (ξ (φ n) ω) ∂(P (φ n)))
          atTop (𝓝 (∫ ω, Φ (fun i => u' (q i).1 (q i).2 ω) * Ψ (ξ' ω) ∂P')))
    {N : ℕ} (qq : Fin N → ℝ≥0 × ℝ) (s' : Fin N → ℝ≥0) (y' c e : Fin N → ℝ)
    (hle' : ∀ j, (qq j).1 ≤ s' j)
    (hAd : ∀ l, IsAdmissible (Ioc ((qq l).1 : ℝ) (s' l) ×ˢ Ioc (qq l).2 (y' l)))
    {β : ℝ → ℝ} (hβ : Continuous β) (t : ℝ≥0) (x h : ℝ) :
    Tendsto (fun n => ∫ ω, ((limb_E (hA (φ n)).adapted (hA (φ n)).mem qq s' y' c
      hle').integral (fun A ω => w A (ξ (φ n) ω)) ω - (u (φ n) t x ω - h -
        ∑ l, e l * β (u (φ n) (qq l).1 (qq l).2 ω))) ^ 2 ∂(P (φ n))) atTop
      (𝓝 (∫ ω, ((limb_E hA'.adapted hA'.mem qq s' y' c hle').integral (fun A ω => w A (ξ' ω)) ω -
        (u' t x ω - h - ∑ l, e l * β (u' (qq l).1 (qq l).2 ω))) ^ 2 ∂P')) := by
  have : IsProbabilityMeasure gI := by unfold gI; infer_instance
  have key := limb_lim hlim hA hA' (Fin.cons (t, x) qq : Fin (N + 1) → ℝ≥0 × ℝ)
    (ι := Option (Fin N))
    (Φ := fun i v => i.elim (-(v 0 - h - ∑ l, e l * β (v (Fin.succ l))))
      (fun l => c l * wfNoise (v (Fin.succ l))))
    (Ψ := fun i z => i.elim 1 (fun l => w (Ioc ((qq l).1 : ℝ) (s' l) ×ˢ Ioc (qq l).2 (y' l)) z))
    (fun i => by
      cases i with
      | none =>
        simp only [Option.elim]
        fun_prop
      | some l => exact continuous_const.mul (limb_nc.comp (continuous_apply _)))
    (fun i => by
      cases i with
      | none => exact measurable_const
      | some l => exact hw.meas _ (hAd l))
    (fun i => by
      cases i with
      | none => exact memLp_const 1
      | some l => exact hw.memLp _ (hAd l))
  simp only [Fin.cons_zero, Fin.cons_succ] at key
  refine (key.congr fun n => integral_congr_ae (ae_of_all _ fun ω => ?_)).trans_eq
    (congrArg 𝓝 (integral_congr_ae (ae_of_all _ fun ω => ?_)))
  · exact congrArg (· ^ 2) (limb_fin (hA (φ n)).adapted (hA (φ n)).mem qq s' y' c e hle' w
      (ξ (φ n)) β t x h ω)
  · exact congrArg (· ^ 2) (limb_fin hA'.adapted hA'.mem qq s' y' c e hle' w ξ' β t x h ω)
private lemma limb_key {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ} (hw : IsWN w) {f : ℝ → ℝ} (hf : Continuous f)
    (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (C : ℝ → ℝ) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hr0 : ∀ n, 0 ≤ r n) (B : ℝ → ℝ) (β : ℕ → ℝ → ℝ) (Cb : ℝ) (hB : Measurable B)
    (hβ : ∀ j, Continuous (β j)) (hβb : ∀ j, ∀ z ∈ Icc (0 : ℝ) 1, |β j z| ≤ Cb)
    (hβB : ∀ z ∈ Icc (0 : ℝ) 1, Tendsto (fun j => β j z) atTop (𝓝 (B z)))
    (Ω : ℕ → Type) [mΩ : ∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (F : ∀ n, Filtration ℝ≥0 (mΩ n)) (ξ : ∀ n, Ω n → ℕ → ℝ) (u : ∀ n, ℝ≥0 → ℝ → Ω n → ℝ)
    (hA : ∀ n, Apx w f C (r n) (P n) (F n) (ξ n) (u n)) (hPL : PL w f β P F ξ u)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (Ω' : Type) (m' : MeasurableSpace Ω') (P' : Measure Ω')
    (F' : Filtration ℝ≥0 m') (ξ' : Ω' → ℕ → ℝ) (u' : ℝ≥0 → ℝ → Ω' → ℝ)
    (hA' : Apx w f C 0 P' F' ξ' u')
    (hlim : ∀ (N : ℕ) (q : Fin N → ℝ≥0 × ℝ) (Φ : (Fin N → ℝ) → ℝ) (Ψ : (ℕ → ℝ) → ℝ), Continuous Φ →
        Measurable Ψ → Integrable Ψ gI →
        Tendsto (fun n => ∫ ω, Φ (fun i => u (φ n) (q i).1 (q i).2 ω) * Ψ (ξ (φ n) ω) ∂(P (φ n)))
          atTop (𝓝 (∫ ω, Φ (fun i => u' (q i).1 (q i).2 ω) * Ψ (ξ' ω) ∂P')))
    (t : ℝ≥0) (x : ℝ) (ht : 0 < (t : ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ E : WalshElementary F', (∫⁻ ω, ∫⁻ p, ENNReal.ofReal ((E.toProcess p ω -
        noiseIntegrand u' t x p ω) ^ 2) ∂volume ∂P' ≤ ENNReal.ofReal ε) ∧
      ∫⁻ ω, ENNReal.ofReal ((E.integral (fun A ω => w A (ξ' ω)) ω -
        (u' t x ω - ha t f x - dr B u' t x ω)) ^ 2) ∂P' ≤ ENNReal.ofReal ε := by
  have := hA'.prob
  have := fun n => (hA n).prob
  have : IsProbabilityMeasure gI := by unfold gI; infer_instance
  obtain ⟨E, η, hη, hE1, hE2⟩ := hPL t x ht
  have hγ := limb_dr (P := P') hA'.meas hA'.mem hB (fun j => (hβ j).measurable) hβb hβB t x
  have hδ : 0 < ε / 171 := by positivity
  obtain ⟨j, hj1, hj2⟩ := ((hη.eventually_le_const (show 0 < ε / 27 by positivity)).and
    (hγ.eventually_le_const (show 0 < ε / 9 by positivity))).exists
  obtain ⟨N, q, s', y', c, e, r₀, hr₀, hle, -, hd⟩ := disc (w := w) hf hfm C (β j)
    (hβ j).continuousOn (hβ j).measurable t ht x (ε / 171) hδ
  generalize hδe : ε / 171 = δ at *
  obtain ⟨qq, hqq⟩ : ∃ qq : Fin N → ℝ≥0 × ℝ, qq = fun l => (((q l).1 : ℝ≥0), ((q l).2 : ℝ)) :=
    ⟨_, rfl⟩
  have hle' : ∀ l, (qq l).1 ≤ s' l := fun l => by rw [hqq]; exact hle l
  -- the error functional converges along the subsequence
  have hAd : ∀ l, IsAdmissible (Ioc ((qq l).1 : ℝ) (s' l) ×ˢ Ioc (qq l).2 (y' l)) := fun l =>
    ⟨measurableSet_Ioc.prod measurableSet_Ioc, by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top⟩
  have hL := limb_hL hw hA hA' hlim qq s' y' c e hle' hAd (hβ j) t x (ha t f x)
  have hrφ : ∀ᶠ n in atTop, r (φ n) ≤ r₀ :=
    (hr.comp hφ.tendsto_atTop).eventually_le_const hr₀
  have hE1' := (hE1.comp hφ.tendsto_atTop).eventually_le_const (ENNReal.ofReal_pos.mpr hδ)
  have hE2' := hφ.tendsto_atTop.eventually (hE2 j δ hδ)
  have hbd := le_of_tendsto (b := 3 * (4 * δ + (ε / 27 + δ) + δ)) hL (by
    filter_upwards [hrφ, hE1', hE2'] with n h1 h2 h3
    obtain ⟨d1, d2⟩ := hd _ _ _ _ _ _ _ (hr0 _) h1 (hA (φ n))
    have hEL := elem_memLp (hA (φ n)).wn (E (φ n))
    have hEL' := elem_memLp (hA (φ n)).wn
      (limb_E (hA (φ n)).adapted (hA (φ n)).mem qq s' y' c hle')
    have hdL := limb_drL (P := P (φ n)) (hA (φ n)).meas (hA (φ n)).mem (hβ j).measurable (hβb j) t x
    have hS := limb_SL (P := P (φ n)) (hA (φ n)).meas (hA (φ n)).mem (hβ j).measurable (hβb j) qq e
    have huL := limb_uL (P := P (φ n)) (hA (φ n)).meas (hA (φ n)).mem t x
    have h4 := limb_iso (hA (φ n)).wn (hA (φ n)).meas t x
      (limb_E (hA (φ n)).adapted (hA (φ n)).mem qq s' y' c hle') (E (φ n)) hδ.le
      (by subst hqq; exact d1) h2
    have h5 := limb_three (hEL'.sub hEL) (hEL.sub ((huL.sub (memLp_const (ha t f x))).sub hdL))
      (hS.sub hdL)
    simp only [Pi.sub_apply] at h5
    have h6 : ∫ ω, ((E (φ n)).integral (fun A ω => w A (ξ (φ n) ω)) ω - (u (φ n) t x ω -
        ha t f x - dr (β j) (u (φ n)) t x ω)) ^ 2 ∂(P (φ n)) ≤ ε / 27 + δ :=
      le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => by ring)))
        (h3.trans (by linarith))
    have h7 : ∫ ω, ((∑ l, e l * β j (u (φ n) (qq l).1 (qq l).2 ω)) -
        dr (β j) (u (φ n)) t x ω) ^ 2 ∂(P (φ n)) ≤ δ := by subst hqq; exact d2
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => ?_))) (h5.trans ?_)
    · ring
    · linarith)
  obtain ⟨d1, d2⟩ := hd _ _ _ _ _ _ _ le_rfl hr₀.le hA'
  refine ⟨limb_E hA'.adapted hA'.mem qq s' y' c hle', ?_, ?_⟩
  · subst hqq
    exact d1.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hEL' := elem_memLp hA'.wn (limb_E hA'.adapted hA'.mem qq s' y' c hle')
  have hdL := limb_drL (P := P') hA'.meas hA'.mem (hβ j).measurable (hβb j) t x
  have hdB := limb_drL (P := P') hA'.meas hA'.mem hB (limb_B hβb hβB) t x
  have hS := limb_SL (P := P') hA'.meas hA'.mem (hβ j).measurable (hβb j) qq e
  have huL := (limb_uL (P := P') hA'.meas hA'.mem t x).sub (memLp_const (ha t f x))
  have h7 : ∫ ω, (dr (β j) u' t x ω - ∑ l, e l * β j (u' (qq l).1 (qq l).2 ω)) ^ 2 ∂P' ≤ δ := by
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => ?_))) d2
    subst hqq
    ring
  have h5 := limb_three (hEL'.sub (huL.sub hS)) (hdL.sub hS) (hdB.sub hdL)
  simp only [Pi.sub_apply] at h5
  have h2 := ofReal_integral_eq_lintegral_ofReal (μ := P')
    ((hEL'.sub (huL.sub hdB)).integrable_sq) (ae_of_all _ fun _ => sq_nonneg _)
  simp only [Pi.sub_apply] at h2
  rw [← h2]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (integral_congr_ae
    (ae_of_all _ fun ω => ?_))) (h5.trans ?_))
  · ring
  · linarith
private theorem limb {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ} (hw : IsWN w) {f : ℝ → ℝ} (hf : Continuous f)
    (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (C : ℝ → ℝ) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hr0 : ∀ n, 0 ≤ r n) (B : ℝ → ℝ) (β : ℕ → ℝ → ℝ) (Cb : ℝ) (hB : Measurable B)
    (hβ : ∀ j, Continuous (β j)) (hβb : ∀ j, ∀ z ∈ Icc (0 : ℝ) 1, |β j z| ≤ Cb)
    (hβB : ∀ z ∈ Icc (0 : ℝ) 1, Tendsto (fun j => β j z) atTop (𝓝 (B z)))
    (Ω : ℕ → Type) [mΩ : ∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (F : ∀ n, Filtration ℝ≥0 (mΩ n)) (ξ : ∀ n, Ω n → ℕ → ℝ) (u : ∀ n, ℝ≥0 → ℝ → Ω n → ℝ)
    (hA : ∀ n, Apx w f C (r n) (P n) (F n) (ξ n) (u n)) (hPL : PL w f β P F ξ u)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (Ω' : Type) (m' : MeasurableSpace Ω') (P' : Measure Ω')
    (F' : Filtration ℝ≥0 m') (ξ' : Ω' → ℕ → ℝ) (u' : ℝ≥0 → ℝ → Ω' → ℝ)
    (hA' : Apx w f C 0 P' F' ξ' u') (hc : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => u' p.1 p.2 ω)
    (hlim : ∀ (N : ℕ) (q : Fin N → ℝ≥0 × ℝ) (Φ : (Fin N → ℝ) → ℝ) (Ψ : (ℕ → ℝ) → ℝ), Continuous Φ →
        Measurable Ψ → Integrable Ψ gI →
        Tendsto (fun n => ∫ ω, Φ (fun i => u (φ n) (q i).1 (q i).2 ω) * Ψ (ξ (φ n) ω) ∂(P (φ n)))
          atTop (𝓝 (∫ ω, Φ (fun i => u' (q i).1 (q i).2 ω) * Ψ (ξ' ω) ∂P'))) :
    Mild B f P' F' (fun A ω => w A (ξ' ω)) u' where
  prob := hA'.prob
  wn := hA'.wn
  adapted := hA'.adapted
  cont := hc
  mem := hA'.mem
  init := fun x => ae_of_all _ (hA'.init x)
  eq := fun t x ht => by
    choose E h1 h2 using fun n : ℕ => limb_key hw hf hfm C r hr hr0 B β Cb hB hβ hβb hβB Ω P F ξ u
      hA hPL φ hφ Ω' m' P' F' ξ' u' hA' hlim t x ht (1 / ((n : ℝ) + 1)) (by positivity)
    have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨fun ω => u' t x ω - ha t f x - dr B u' t x ω, ⟨E,
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) h1,
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) h2⟩,
      ae_of_all _ fun ω => ?_⟩
    have e : ha t f x = heatFlow f t x := by simp [ha, heatFlow, ht.ne']
    simp only [e]
    ring
private theorem lim {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ} (hw : IsWN w) {f : ℝ → ℝ} (hf : Continuous f)
    (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) (C : ℝ → ℝ) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hr0 : ∀ n, 0 ≤ r n) (B : ℝ → ℝ) (β : ℕ → ℝ → ℝ) (Cb : ℝ) (hB : Measurable B)
    (hβ : ∀ j, Continuous (β j)) (hβb : ∀ j, ∀ z ∈ Icc (0 : ℝ) 1, |β j z| ≤ Cb)
    (hβB : ∀ z ∈ Icc (0 : ℝ) 1, Tendsto (fun j => β j z) atTop (𝓝 (B z)))
    (Ω : ℕ → Type) [mΩ : ∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (F : ∀ n, Filtration ℝ≥0 (mΩ n)) (ξ : ∀ n, Ω n → ℕ → ℝ) (u : ∀ n, ℝ≥0 → ℝ → Ω n → ℝ)
    (hA : ∀ n, Apx w f C (r n) (P n) (F n) (ξ n) (u n)) (hPL : PL w f β P F ξ u) :
    ∃ (Ω' : Type) (m' : MeasurableSpace Ω') (P' : Measure Ω') (F' : Filtration ℝ≥0 m')
      (ξ' : Ω' → ℕ → ℝ) (u' : ℝ≥0 → ℝ → Ω' → ℝ), Apx w f C 0 P' F' ξ' u' ∧
      Mild B f P' F' (fun A ω => w A (ξ' ω)) u' := by
  obtain ⟨φ, Ω', m', P', F', ξ', u', hφ, hA', hc, hlim⟩ :=
    lima hw hf hfm C r hr hr0 Ω P F ξ u hA
  exact ⟨Ω', m', P', F', ξ', u', hA', limb hw hf hfm C r hr hr0 B β Cb hB hβ hβb hβB Ω P F ξ u
    hA hPL φ hφ Ω' m' P' F' ξ' u' hA' hc hlim⟩

/-! ### Existence for Lipschitz drifts -/

private theorem ex1 {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ} (hw : IsWN w) (Cb : ℝ) : ∃ C : ℝ → ℝ,
    ∀ (f : ℝ → ℝ), Continuous f → (∀ x, f x ∈ Icc (0 : ℝ) 1) → ∀ (β : ℝ → ℝ) (Lp : ℝ),
        Continuous β →
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |β x - β y| ≤ Lp * |x - y|) → 0 ≤ β 0 → β 1 ≤ 0 →
      (∀ z ∈ Icc (0 : ℝ) 1, |β z| ≤ Cb) →
      ∃ (Ω' : Type) (m' : MeasurableSpace Ω') (P' : Measure Ω') (F' : Filtration ℝ≥0 m')
        (ξ' : Ω' → ℕ → ℝ) (u' : ℝ≥0 → ℝ → Ω' → ℝ), Apx w f C 0 P' F' ξ' u' ∧
        Mild β f P' F' (fun A ω => w A (ξ' ω)) u' := by
  obtain ⟨C, hC⟩ := scheme hw Cb
  refine ⟨C, fun f hf hfm β Lp hβ hL h0 h1 hb => ?_⟩
  obtain ⟨r, F, u, hr, hr0, hA, hPL⟩ := hC f hf hfm β Lp hβ hL h0 h1 hb
  exact lim hw hf hfm C r hr hr0 β (fun _ => β) Cb hβ.measurable (fun _ => hβ) (fun _ => hb)
    (fun z _ => tendsto_const_nhds) (fun _ => ℕ → ℝ) (fun _ => gI) (fun _ => F)
        (fun _ => id) u hA hPL

/-! ### The coalescing-particle function -/

/-- properties of the approximation `ε⁻¹ (1 - E ∏ v)` -/
private structure UcoQ (ε C : ℝ) (V : ℝ → Multiset ℝ → ℝ) : Prop where
  nonneg : ∀ t L, 0 ≤ V t L
  le_card : ∀ t L, V t L ≤ L.card
  sub : ∀ t L L', V t (L + L') ≤ V t L + V t L'
  mono : ∀ t L L', V t L ≤ V t (L + L')
  zero : ∀ L, V 0 L = ∑ k ∈ Finset.range L.card, (1 - ε) ^ k
  meas : ∀ n : ℕ, Measurable (fun p : ℝ × (Fin n → ℝ) => V p.1 (cf p.2))
  hier : Hier 1 V (fun _ _ _ => 0)
  rep : ∀ t, 0 < t → t ≤ 1 → ∀ (k : ℕ) (x : ℝ), V t (Multiset.replicate k x) ≤ C / Real.sqrt t

private lemma uco_ce_meas {a : ℝ → Multiset ℝ → ℝ}
    (ha : ∀ n : ℕ, Measurable (fun p : ℝ × (Fin n → ℝ) => a p.1 (cf p.2))) {n : ℕ} (j : Fin n) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => a p.1 (ce p.2 j)) := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
    simp_rw [ce_eq_cf]
    have h1 : Measurable fun p : ℝ × (Fin (n + 1) → ℝ) => (p.1, p.2 ∘ j.succAbove) :=
      measurable_fst.prodMk
        (measurable_pi_iff.2 fun i => (measurable_pi_apply (j.succAbove i)).comp measurable_snd)
    exact (ha n).comp h1

/-- the collision difference -/
private noncomputable def ucoD (a : ℝ → Multiset ℝ → ℝ) {n : ℕ} (i j : Fin n) (s : ℝ)
    (w : Fin n → ℝ) : ℝ := a s (ce w j) - a s (cf (Function.update w j (w i)))

private lemma uco_D_meas {a : ℝ → Multiset ℝ → ℝ}
    (ha : ∀ n : ℕ, Measurable (fun p : ℝ × (Fin n → ℝ) => a p.1 (cf p.2))) {n : ℕ} (i j : Fin n) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => ucoD a i j p.1 p.2) := by
  have h1 : Measurable fun p : ℝ × (Fin n → ℝ) => (p.1, Function.update p.2 j (p.2 i)) := by
    refine measurable_fst.prodMk (measurable_pi_iff.2 fun k => ?_)
    by_cases hk : k = j
    · subst hk
      simp only [Function.update_self]
      exact (measurable_pi_apply i).comp measurable_snd
    · simp only [Function.update_of_ne hk]
      exact (measurable_pi_apply k).comp measurable_snd
  exact (uco_ce_meas ha j).sub ((ha n).comp h1)

private lemma uco_D_bd {a : ℝ → Multiset ℝ → ℝ} {K : ℕ → ℝ} (hK : ∀ s L, |a s L| ≤ K L.card)
    {n : ℕ} (i j : Fin n) (s : ℝ) (w : Fin n → ℝ) : |ucoD a i j s w| ≤ K (n - 1) + K n := by
  have h1 := hK s (ce w j)
  have h2 := hK s (cf (Function.update w j (w i)))
  rw [ce_card] at h1
  rw [cf_card] at h2
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private lemma uco_col_intble {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ w, |φ w| ≤ C) (r : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    Integrable (fun w : Fin n → ℝ =>
      (∏ k, heatKernel r (x k - w k)) * (heatKernel r (x j - w i) * φ w)) := by
  rcases le_or_gt r 0 with hr | hr
  · have h0 : ∀ y, heatKernel r y = 0 := fun y => by
      have h1 : 2 * Real.pi * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hr
      simp [heatKernel, Real.sqrt_eq_zero_of_nonpos h1]
    simp [h0]
  · have hm : Measurable fun w : Fin n → ℝ => heatKernel r (x j - w i) :=
      (hk_cont r).measurable.comp (measurable_const.sub (measurable_pi_apply i))
    refine PP_integrable hr (hm.mul hφ) (C := 1 / Real.sqrt r * C) (fun w => ?_) x
    rw [Pi.mul_apply, abs_mul, abs_of_nonneg (hk_nonneg _ _)]
    exact mul_le_mul (hk_le_one_div_sqrt hr _) (hC w) (abs_nonneg _) (by positivity)

private lemma uco_PP_lin {n : ℕ} {r : ℝ} {x : Fin n → ℝ} {ψ φ : (Fin n → ℝ) → ℝ} (α β : ℝ)
    (h1 : Integrable (fun w : Fin n → ℝ => (∏ i, heatKernel r (x i - w i)) * ψ w))
    (h2 : Integrable (fun w : Fin n → ℝ => (∏ i, heatKernel r (x i - w i)) * φ w)) :
    PP r (fun w => α * ψ w + β * φ w) x = α * PP r ψ x + β * PP r φ x := by
  unfold PP
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul _) (h2.const_mul _)]
  exact integral_congr_ae (Eventually.of_forall fun w => by dsimp only; ring)

private lemma uco_src {n : ℕ} (t : ℝ) (x : Fin n → ℝ) :
    ∫ s in (0 : ℝ)..t, PP (t - s) (fun _ => (0 : ℝ)) x = 0 := by simp [PP]

private lemma uco_lin {T : ℝ} {a b : ℝ → Multiset ℝ → ℝ} {K K' : ℕ → ℝ}
    (ha : Hier T a (fun _ _ _ => 0)) (hb : Hier T b (fun _ _ _ => 0))
    (ham : ∀ n : ℕ, Measurable (fun p : ℝ × (Fin n → ℝ) => a p.1 (cf p.2)))
    (hbm : ∀ n : ℕ, Measurable (fun p : ℝ × (Fin n → ℝ) => b p.1 (cf p.2)))
    (haK : ∀ s L, |a s L| ≤ K L.card) (hbK : ∀ s L, |b s L| ≤ K' L.card) (α β : ℝ) :
    Hier T (fun t L => α * a t L + β * b t L) (fun _ _ _ => 0) := by
  intro n x t ht htT
  have e1 := ha n x t ht htT
  have e2 := hb n x t ht htT
  rw [uco_src, add_zero] at e1 e2 ⊢
  have p1 : PP t (fun w => α * a 0 (cf w) + β * b 0 (cf w)) x =
      α * PP t (fun w => a 0 (cf w)) x + β * PP t (fun w => b 0 (cf w)) x := by
    refine uco_PP_lin α β (PP_integrable ht ((ham n).comp measurable_prodMk_left) (C := K n)
      (fun w => ?_) x) (PP_integrable ht ((hbm n).comp measurable_prodMk_left) (C := K' n)
      (fun w => ?_) x)
    · simpa [cf_card] using haK 0 (cf w)
    · simpa [cf_card] using hbK 0 (cf w)
  have p2 : ∀ i j : Fin n, (∫ s in (0 : ℝ)..t, PP (t - s) (fun w => heatKernel (t - s) (x j - w i) *
        ((α * a s (ce w j) + β * b s (ce w j)) - (α * a s (cf (Function.update w j (w i))) +
          β * b s (cf (Function.update w j (w i)))))) x) =
      α * (∫ s in (0 : ℝ)..t, PP (t - s) (fun w => heatKernel (t - s) (x j - w i) *
        ucoD a i j s w) x) +
      β * (∫ s in (0 : ℝ)..t, PP (t - s) (fun w => heatKernel (t - s) (x j - w i) *
        ucoD b i j s w) x) := by
    intro i j
    have i1 := PP_col_intble (uco_D_meas ham i j) (uco_D_bd haK i j) t ht.le x i j
    have i2 := PP_col_intble (uco_D_meas hbm i j) (uco_D_bd hbK i j) t ht.le x i j
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have m1 : Measurable (ucoD a i j s) := (uco_D_meas ham i j).comp measurable_prodMk_left
    have m2 : Measurable (ucoD b i j s) := (uco_D_meas hbm i j).comp measurable_prodMk_left
    rw [← uco_PP_lin α β (uco_col_intble m1 (uco_D_bd haK i j s) _ x i j)
      (uco_col_intble m2 (uco_D_bd hbK i j s) _ x i j)]
    congr 1
    funext w
    simp only [ucoD]
    ring
  simp only [p1, p2, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [e1, e2]
  simp only [ucoD]
  ring

section field
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {u : ℝ≥0 → ℝ → Ω → ℝ}

omit mΩ in
private lemma uco_prod_mem (hu : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1) (t : ℝ≥0) (ω : Ω)
    (L : Multiset ℝ) : (L.map (fun x => u t x ω)).prod ∈ Icc (0 : ℝ) 1 := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact ⟨mul_nonneg (hu t a ω).1 ih.1, (mul_le_of_le_one_left ih.1 (hu t a ω).2).trans ih.2⟩

private lemma uco_prod_meas (hm : ∀ t x, Measurable (u t x)) (t : ℝ≥0) (L : Multiset ℝ) :
    Measurable (fun ω => (L.map (fun x => u t x ω)).prod) := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (hm t a).mul ih

private lemma uco_prod_int (hu : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1) (hm : ∀ t x, Measurable (u t x))
    (t : ℝ≥0) (L : Multiset ℝ) : Integrable (fun ω => (L.map (fun x => u t x ω)).prod) P :=
  Integrable.of_bound (uco_prod_meas hm t L).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (uco_prod_mem hu t ω L).1]
      exact (uco_prod_mem hu t ω L).2)

private lemma uco_one_sub (hu : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1) (hm : ∀ t x, Measurable (u t x))
    (t : ℝ≥0) (L : Multiset ℝ) : 1 - mom P (fun _ => 1) u t L =
      ∫ ω, (1 - (L.map (fun x => u t x ω)).prod) ∂P := by
  rw [integral_sub (integrable_const _) (uco_prod_int hu hm t L)]
  simp [mom]

private lemma uco_mom_zero {ε : ℝ} (hi : ∀ x, ∀ᵐ ω ∂P, u 0 x ω = 1 - ε) (L : Multiset ℝ) :
    mom P (fun _ => 1) u 0 L = (1 - ε) ^ L.card := by
  have h : ∀ᵐ ω ∂P, (L.map (fun x => u 0 x ω)).prod = (1 - ε) ^ L.card := by
    induction L using Multiset.induction_on with
    | empty => simp
    | cons a L ih =>
      filter_upwards [ih, hi a] with ω h1 h2
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, h1, h2]
      ring
  unfold mom
  rw [integral_congr_ae (g := fun _ => (1 - ε) ^ L.card) (h.mono fun ω h => by simp [h])]
  simp
private lemma uco_hsub (hu : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1) (hm : ∀ t x, Measurable (u t x))
    (t : ℝ≥0) (L L' : Multiset ℝ) : 1 - mom P (fun _ => 1) u t (L + L') ≤
      (1 - mom P (fun _ => 1) u t L) + (1 - mom P (fun _ => 1) u t L') := by
  have hI : ∀ L : Multiset ℝ, Integrable (fun ω => 1 - (L.map (fun x => u t x ω)).prod) P :=
    fun L => (integrable_const (1 : ℝ)).sub (uco_prod_int (P := P) hu hm t L)
  rw [uco_one_sub hu hm, uco_one_sub hu hm, uco_one_sub hu hm, ← integral_add (hI L) (hI L')]
  refine integral_mono (hI (L + L')) ((hI L).add (hI L')) fun ω => ?_
  have h1 := (uco_prod_mem hu t ω L).2
  have h2 := (uco_prod_mem hu t ω L').2
  simp only [Multiset.map_add, Multiset.prod_add]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

private lemma uco_hmono (hu : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1) (hm : ∀ t x, Measurable (u t x))
    (t : ℝ≥0) (L L' : Multiset ℝ) : 1 - mom P (fun _ => 1) u t L ≤
      1 - mom P (fun _ => 1) u t (L + L') := by
  have hI : ∀ L : Multiset ℝ, Integrable (fun ω => 1 - (L.map (fun x => u t x ω)).prod) P :=
    fun L => (integrable_const (1 : ℝ)).sub (uco_prod_int (P := P) hu hm t L)
  rw [uco_one_sub hu hm, uco_one_sub hu hm]
  refine integral_mono (hI L) (hI (L + L')) fun ω => ?_
  have h1 := uco_prod_mem hu t ω L
  have h2 := (uco_prod_mem hu t ω L').2
  simp only [Multiset.map_add, Multiset.prod_add]
  nlinarith [mul_nonneg h1.1 (sub_nonneg.2 h2)]

private lemma uco_hrep (hu : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1) (hm : ∀ t x, Measurable (u t x))
    (t : ℝ≥0) (k : ℕ) (x : ℝ) : 1 - mom P (fun _ => 1) u t (Multiset.replicate k x) ≤
      P.real {ω | u t x ω < 1} := by
  have hI : ∀ L : Multiset ℝ, Integrable (fun ω => 1 - (L.map (fun x => u t x ω)).prod) P :=
    fun L => (integrable_const (1 : ℝ)).sub (uco_prod_int (P := P) hu hm t L)
  have hms : MeasurableSet {ω | u t x ω < 1} := measurableSet_lt (hm _ _) measurable_const
  rw [uco_one_sub hu hm, ← integral_indicator_one hms]
  refine integral_mono (hI _) ((integrable_const (1 : ℝ)).indicator hms) fun ω => ?_
  by_cases hω : u t x ω < 1
  · have := (uco_prod_mem hu t ω (Multiset.replicate k x)).1
    rw [indicator_of_mem (show ω ∈ {ω | u t x ω < 1} from hω)]
    simp only [Pi.one_apply]
    linarith
  · have h3 : u t x ω = 1 := le_antisymm (hu _ _ _).2 (not_lt.1 hω)
    simp [h3]

private lemma uco_hab (hu : ∀ t x ω, u t x ω ∈ Icc (0 : ℝ) 1) (hm : ∀ t x, Measurable (u t x))
    (t : ℝ≥0) (L : Multiset ℝ) : |mom P (fun _ => 1) u t L| ≤ 1 := by
  have h1 : 0 ≤ mom P (fun _ => 1) u t L :=
    integral_nonneg fun ω => by simpa using (uco_prod_mem hu t ω L).1
  have h2 : 0 ≤ 1 - mom P (fun _ => 1) u t L := by
    rw [uco_one_sub hu hm]
    exact integral_nonneg fun ω => by simpa using (uco_prod_mem hu t ω L).2
  rw [abs_of_nonneg h1]
  linarith

private lemma uco_hone {ε : ℝ} (hi : ∀ x, ∀ᵐ ω ∂P, u 0 x ω = 1 - ε)
    (hH : ∀ T, Hier T (fun r L => mom P (fun _ => 1) u r.toNNReal L) (fun _ _ _ => 0))
    (t : ℝ≥0) (y : ℝ) : mom P (fun _ => 1) u t {y} = 1 - ε := by
  have hz := fun L => uco_mom_zero (P := P) hi L
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with h0 | h0
  · rw [← h0, hz]
    simp
  · have ht : (0 : ℝ) < t := by exact_mod_cast h0
    have h := hH t 1 (fun _ => y) t ht le_rfl
    have hc : ∀ w : Fin 1 → ℝ, cf w = {w 0} := fun w => by simp [cf]
    have hI0 : Finset.Ioi (0 : Fin 1) = ∅ := by decide
    simp only [uco_src, Real.toNNReal_coe, Real.toNNReal_zero, hz, cf_card, PP_const ht,
      Fin.sum_univ_one, hI0, Finset.sum_empty] at h
    simpa [hc] using h
end field

private lemma uco_one_hier (T : ℝ) : Hier T (fun _ _ => 1) (fun _ _ _ => 0) := by
  intro n x t ht _
  rw [uco_src, PP_const ht]
  simp [PP]

private lemma uco_mk {a : ℝ → Multiset ℝ → ℝ} {ε C : ℝ} (hε : 0 < ε)
    (hH : Hier 1 a (fun _ _ _ => 0))
    (hma : ∀ n : ℕ, Measurable (fun p : ℝ × (Fin n → ℝ) => a p.1 (cf p.2)))
    (hab : ∀ t L, |a t L| ≤ 1) (h0 : ∀ t, a t 0 = 1) (hone : ∀ t y, a t {y} = 1 - ε)
    (hsub : ∀ t L L', 1 - a t (L + L') ≤ (1 - a t L) + (1 - a t L'))
    (hmo : ∀ t L L', 1 - a t L ≤ 1 - a t (L + L')) (hz : ∀ L, a 0 L = (1 - ε) ^ L.card)
    (hre : ∀ t, 0 < t → t ≤ 1 → ∀ (k : ℕ) (x : ℝ),
      1 - a t (Multiset.replicate k x) ≤ C * ε / Real.sqrt t) :
    UcoQ ε C (fun t L => ε⁻¹ * (1 - a t L)) := by
  have hei : 0 ≤ ε⁻¹ := by positivity
  have hsub : ∀ t L L', ε⁻¹ * (1 - a t (L + L')) ≤ ε⁻¹ * (1 - a t L) + ε⁻¹ * (1 - a t L') := by
    intro t L L'
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hsub t L L') hei
  refine ⟨?_, ?_, hsub, ?_, ?_, ?_, ?_, ?_⟩
  · intro t L
    exact mul_nonneg hei (sub_nonneg.2 (abs_le.1 (hab t L)).2)
  · intro t L
    induction L using Multiset.induction_on with
    | empty => simp [h0]
    | cons b L ih =>
      have h1 := hsub t {b} L
      have h2 : ε⁻¹ * (1 - (1 - ε)) = 1 := by
        rw [sub_sub_cancel, inv_mul_cancel₀ hε.ne']
      rw [hone, Multiset.singleton_add, h2] at h1
      rw [Multiset.card_cons]
      push_cast
      linarith
  · intro t L L'
    exact mul_le_mul_of_nonneg_left (hmo _ L L') hei
  · intro L
    have h1 := mul_neg_geom_sum (1 - ε) L.card
    rw [hz, ← h1, sub_sub_cancel, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
  · exact fun n => ((measurable_const.sub (hma n)).const_mul _)
  · have h := uco_lin (uco_one_hier 1) hH (fun n => measurable_const) hma (K := fun _ => 1)
      (K' := fun _ => 1) (fun _ _ => by simp) (fun s L => hab _ L) ε⁻¹ (-ε⁻¹)
    have he : (fun t L => ε⁻¹ * (1 - a t L)) = fun (t : ℝ) L => ε⁻¹ * 1 + -ε⁻¹ * a t L := by
      funext t L
      ring
    rw [he]
    exact h
  · intro t ht ht1 k x
    calc ε⁻¹ * (1 - a t (Multiset.replicate k x))
        ≤ ε⁻¹ * (C * ε / Real.sqrt t) := mul_le_mul_of_nonneg_left (hre t ht ht1 k x) hei
      _ = C / Real.sqrt t := by field_simp

private lemma uco_sol_hier {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → ℝ → Ω → ℝ} {f : ℝ → ℝ}
    (hS : Sol (fun _ => 0) f P F u) (T : ℝ) :
    Hier T (fun r L => mom P (fun _ => 1) u r.toNNReal L) (fun _ _ _ => 0) := by
  have h := hier_of_sol measurable_const (C := 0) (by simp) hS 0 (fun _ => 1) measurable_const
    (by simp) T
  simp only [zero_add, zero_mul, mul_zero, integral_zero, Finset.sum_const_zero] at h
  exact h

private lemma uco_nn_meas (n : ℕ) {A : ℝ≥0 → Multiset ℝ → ℝ}
    (h : Measurable (fun p : ℝ≥0 × (Fin n → ℝ) => A p.1 (cf p.2))) :
    Measurable fun p : ℝ × (Fin n → ℝ) => A p.1.toNNReal (cf p.2) := by
  have h2 : Measurable fun p : ℝ × (Fin n → ℝ) => (p.1.toNNReal, p.2) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  exact h.comp h2

private lemma uco_sol_meas {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : ℝ≥0 → ℝ → Ω → ℝ} (hm : ∀ t x, Measurable (u t x))
    (hc : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => u p.1 p.2 ω) (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => mom P (fun _ => 1) u p.1.toNNReal (cf p.2)) :=
  uco_nn_meas n (A := mom P (fun _ => 1) u)
    (mom_meas (P := P) (G := fun _ => 1) measurable_const (field_meas hm hc) n)

private lemma uco_of_sol {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → ℝ → Ω → ℝ} {ε C : ℝ} (hε : 0 < ε)
    (hS : Sol (fun _ => 0) (fun _ => 1 - ε) P F u)
    (hcore : ∀ (t : ℝ≥0) (x : ℝ), 0 < (t : ℝ) → (t : ℝ) ≤ 1 →
      P.real {ω | u t x ω < 1} ≤ C * ε / Real.sqrt t) : ∃ V, UcoQ ε C V := by
  have hP := hS.prob
  have hm : ∀ t x, Measurable (u t x) := fun t x => (hS.adapted t x).mono (F.le t) le_rfl
  refine ⟨_, uco_mk (a := fun r L => mom P (fun _ => 1) u r.toNNReal L) hε (uco_sol_hier hS 1)
    (uco_sol_meas hm hS.cont) (fun t L => uco_hab hS.mem hm _ L) (fun t => by simp [mom])
    (fun t y => uco_hone hS.init (uco_sol_hier hS) _ y)
    (fun t L L' => uco_hsub hS.mem hm _ L L') (fun t L L' => uco_hmono hS.mem hm _ L L')
    (fun L => ?_) (fun t ht ht1 k x => ?_)⟩
  · simp only [Real.toNNReal_zero]
    exact uco_mom_zero hS.init L
  · have h1 := hcore t.toNNReal x (by simpa using ht) (by simpa using ht1)
    rw [Real.coe_toNNReal t ht.le] at h1
    exact (uco_hrep hS.mem hm _ k x).trans h1

private lemma uco_ex : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ V, UcoQ ε C V := by
  obtain ⟨C, hC, hcore⟩ := core
  obtain ⟨wn, hwn⟩ := exists_wn
  obtain ⟨C', hC'⟩ := ex1 hwn 0
  refine ⟨C, hC, fun ε hε hε1 => ?_⟩
  have hf : ∀ x : ℝ, (1 - ε) ∈ Icc (0 : ℝ) 1 := fun _ => ⟨by linarith, by linarith⟩
  obtain ⟨Ω, mΩ, P, F, ξ, u, -, hu⟩ := hC' (fun _ => 1 - ε) continuous_const hf (fun _ => 0) 0
    continuous_const (by simp) le_rfl le_rfl (by simp)
  have hS : Sol (fun _ => 0) (fun _ => 1 - ε) P F u :=
    sol_of_mild measurable_const (C := 0) (by simp) continuous_const hf hu
  exact uco_of_sol hε hS (hcore Ω mΩ P F u ε hε hε1 hS)

private lemma uco_abs {ε C : ℝ} {V : ℝ → Multiset ℝ → ℝ} (h : UcoQ ε C V) (s : ℝ)
    (L : Multiset ℝ) : |V s L| ≤ (fun n : ℕ => (n : ℝ)) L.card := by
  rw [abs_of_nonneg (h.nonneg s L)]
  exact h.le_card s L

private lemma uco_key {ε ε' C : ℝ} {V V' : ℝ → Multiset ℝ → ℝ} (h : UcoQ ε C V)
    (h' : UcoQ ε' C V') (h0 : ∀ L, V' 0 L ≤ V 0 L) (n : ℕ) : ∀ (x : Fin n → ℝ) (t : ℝ), 0 < t →
      t ≤ 1 → V' t (cf x) ≤ V t (cf x) := by
  induction n with
  | zero =>
    intro x t _ _
    have h1 := h'.le_card t (cf x)
    rw [cf_card] at h1
    exact (h1.trans (by simp)).trans (h.nonneg t (cf x))
  | succ n ih =>
    have hl := uco_lin h.hier h'.hier h.meas h'.meas (uco_abs h) (uco_abs h') 1 (-1)
    have hb : ∀ (s : ℝ) (L : Multiset ℝ), L.card ≤ n + 1 →
        |1 * V s L + -1 * V' s L| ≤ ((n + 1 : ℕ) : ℝ) := by
      intro s L hL
      have h3 : (L.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hL
      rw [abs_le]
      constructor <;> linarith [h.nonneg s L, h'.nonneg s L, h.le_card s L, h'.le_card s L]
    have hm := ((h.meas (n + 1)).const_mul 1).add ((h'.meas (n + 1)).const_mul (-1))
    intro x t ht ht1
    have := cmp (T := 1) (fun s w => 1 * V s (cf w) + -1 * V' s (cf w))
      (fun w => 1 * V 0 (cf w) + -1 * V' 0 (cf w)) (fun _ _ => 0)
      (fun (i j : Fin (n + 1)) s w => 1 * V s (ce w j) + -1 * V' s (ce w j)) 0 le_rfl
      ((n + 1 : ℕ) : ℝ) hm (hm.comp measurable_prodMk_left) measurable_const
      (fun i j => ((uco_ce_meas h.meas j).const_mul 1).add ((uco_ce_meas h'.meas j).const_mul (-1)))
      (fun s w => hb s _ (cf_card w).le) (fun w => hb 0 _ (cf_card w).le) (fun s w => by
        rw [abs_zero]
        positivity)
      (fun i j s w => hb s _ (by simp [ce_card])) (fun w => by linarith [h0 (cf w)])
      (fun _ _ _ _ => le_rfl) (fun i j s w _ hs hs1 => by
        have := ih (w ∘ j.succAbove) s hs hs1
        rw [← ce_eq_cf] at this
        linarith)
      (fun i j s w c => by simp only [ce_update]) (fun t x ht ht1 => by
        have := hl (n + 1) x t ht ht1
        simpa only [zero_mul, sub_zero] using this) t x ht ht1
    linarith

private lemma uco_anti {ε ε' C : ℝ} {V V' : ℝ → Multiset ℝ → ℝ} (h : UcoQ ε C V)
    (h' : UcoQ ε' C V') (hε : ε ≤ ε') (h1 : ε' ≤ 1) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (L : Multiset ℝ) : V' t L ≤ V t L := by
  have h0 : ∀ L, V' 0 L ≤ V 0 L := by
    intro L
    rw [h.zero, h'.zero]
    exact Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (by linarith) (by linarith) k
  rcases eq_or_lt_of_le ht0 with ht | ht
  · rw [← ht]
    exact h0 L
  · obtain ⟨x, hx⟩ := exists_cf L
    rw [← hx]
    exact uco_key h h' h0 _ x t ht ht1

private lemma uco_col_lim {n : ℕ} {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) (i j : Fin n)
    {φ : ℕ → ℝ → (Fin n → ℝ) → ℝ} {ψ : ℝ → (Fin n → ℝ) → ℝ}
    (hφ : ∀ m, Measurable fun p : ℝ × (Fin n → ℝ) => φ m p.1 p.2) {C : ℝ}
    (hC : ∀ m s w, |φ m s w| ≤ C) (hl : ∀ s w, Tendsto (fun m => φ m s w) atTop (𝓝 (ψ s w))) :
    Tendsto (fun m => ∫ s in (0 : ℝ)..t, PP (t - s) (fun w => heatKernel (t - s) (x j - w i) *
      φ m s w) x) atTop (𝓝 (∫ s in (0 : ℝ)..t, PP (t - s) (fun w => heatKernel (t - s) (x j - w i) *
      ψ s w) x)) := by
  have hC0 : |C| = C := abs_of_nonneg ((abs_nonneg _).trans (hC 0 0 x))
  have hcb : ∀ s : ℝ, Integrable (fun w : Fin n → ℝ => (∏ k, heatKernel (t - s) (x k - w k)) *
      (heatKernel (t - s) (x j - w i) * C)) := fun s =>
    uco_col_intble measurable_const (fun _ => hC0.le) (t - s) x i j
  have hnn : ∀ (s : ℝ) (w : Fin n → ℝ), 0 ≤ (∏ k, heatKernel (t - s) (x k - w k)) :=
    fun s w => Finset.prod_nonneg fun k _ => hk_nonneg _ _
  have hbd : ∀ m s w, ‖(∏ k, heatKernel (t - s) (x k - w k)) *
      (heatKernel (t - s) (x j - w i) * φ m s w)‖ ≤ (∏ k, heatKernel (t - s) (x k - w k)) *
      (heatKernel (t - s) (x j - w i) * C) := by
    intro m s w
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hnn s w), abs_of_nonneg (hk_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC m s w) (hk_nonneg _ _)) (hnn s w)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun s => PP (t - s) (fun w => heatKernel (t - s) (x j - w i) * C) x)
    (Eventually.of_forall fun m => ?_) (Eventually.of_forall fun m => ?_) ?_ ?_
  · have := (PP_col_intble (hφ m) (hC m) t ht.le x i j).aestronglyMeasurable
    rwa [uIoc_of_le ht.le]
  · refine Eventually.of_forall fun s _ => ?_
    exact norm_integral_le_of_norm_le (hcb s) (Eventually.of_forall fun w => hbd m s w)
  · exact PP_col_intble (φ := fun _ _ => C) measurable_const (fun _ _ => hC0.le) t ht.le x i j
  · refine Eventually.of_forall fun s _ => ?_
    refine tendsto_integral_of_dominated_convergence _ (fun m => ?_) (hcb s)
      (fun m => Eventually.of_forall fun w => hbd m s w)
      (Eventually.of_forall fun w => ((hl s w).const_mul _).const_mul _)
    exact (uco_col_intble ((hφ m).comp measurable_prodMk_left) (hC m s) (t - s) x i j).1

private lemma uco_hier_lim {T : ℝ} {V : ℕ → ℝ → Multiset ℝ → ℝ} {U : ℝ → Multiset ℝ → ℝ}
    {K : ℕ → ℝ} (hV : ∀ m, Hier T (V m) (fun _ _ _ => 0))
    (hm : ∀ m (n : ℕ), Measurable (fun p : ℝ × (Fin n → ℝ) => V m p.1 (cf p.2)))
    (hK : ∀ m s L, |V m s L| ≤ K L.card)
    (hl : ∀ s L, Tendsto (fun m => V m s L) atTop (𝓝 (U s L))) : Hier T U (fun _ _ _ => 0) := by
  intro n x t ht htT
  refine tendsto_nhds_unique (hl t (cf x)) ?_
  rw [funext fun m => hV m n x t ht htT]
  refine Tendsto.add (Tendsto.add ?_ tendsto_const_nhds)
    (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_)
  · have hb : ∀ m (w : Fin n → ℝ), |V m 0 (cf w)| ≤ K n := fun m w => by
      simpa [cf_card] using hK m 0 (cf w)
    have hK0 : |K n| = K n := abs_of_nonneg ((abs_nonneg _).trans (hb 0 x))
    refine tendsto_integral_of_dominated_convergence
      (fun w => (∏ i, heatKernel t (x i - w i)) * K n) (fun m => ?_)
      (PP_integrable ht measurable_const (fun _ => hK0.le) x)
      (fun m => Eventually.of_forall fun w => ?_)
      (Eventually.of_forall fun w => (hl 0 (cf w)).const_mul _)
    · exact (PP_integrable ht ((hm m n).comp measurable_prodMk_left) (hb m) x).1
    · have h0 : 0 ≤ ∏ i, heatKernel t (x i - w i) := Finset.prod_nonneg fun k _ => hk_nonneg _ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left (hb m w) h0
  · exact uco_col_lim ht x i j (φ := fun m => ucoD (V m) i j) (ψ := ucoD U i j)
      (fun m => uco_D_meas (hm m) i j) (fun m => uco_D_bd (hK m) i j)
      (fun s w => (hl s _).sub (hl s _))

private lemma uco_clamp {V : ℝ → Multiset ℝ → ℝ} {c : ℝ → ℝ} (hc : ∀ t, 0 ≤ t → t ≤ 1 → c t = t)
    (hV : Hier 1 V (fun _ _ _ => 0)) : Hier 1 (fun t L => V (c t) L) (fun _ _ _ => 0) := by
  intro n x t ht ht1
  have h := hV n x t ht ht1
  simp only [hc t ht.le ht1, hc 0 le_rfl zero_le_one]
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.le] at hs
  simp only [hc s hs.1 (hs.2.trans ht1)]

private lemma uco_lim {ε : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) {V : ℕ → ℝ → Multiset ℝ → ℝ}
    (hV : ∀ m, UcoQ (ε m) C (V m)) (hε : Tendsto ε atTop (𝓝 0))
    (hm : ∀ t, 0 ≤ t → t ≤ 1 → ∀ L, Monotone fun m => V m t L) : ∃ U, IsU U C := by
  obtain ⟨c, hc0, hc1, hc, hcm⟩ : ∃ c : ℝ → ℝ, (∀ t, 0 ≤ c t) ∧ (∀ t, c t ≤ 1) ∧
      (∀ t, 0 ≤ t → t ≤ 1 → c t = t) ∧ Measurable c :=
    ⟨fun t => max 0 (min t 1), fun t => le_max_left _ _,
      fun t => max_le zero_le_one (min_le_right _ _), fun t h0 h1 => by
        simp only [min_eq_left h1, max_eq_right h0],
      measurable_const.max (measurable_id.min measurable_const)⟩
  have hl : ∀ t L, Tendsto (fun m => V m (c t) L) atTop (𝓝 (⨆ m, V m (c t) L)) := fun t L =>
    tendsto_atTop_ciSup (hm _ (hc0 t) (hc1 t) L)
      ⟨L.card, by rintro _ ⟨m, rfl⟩; exact (hV m).le_card _ L⟩
  have hWm : ∀ m (n : ℕ), Measurable (fun p : ℝ × (Fin n → ℝ) => V m (c p.1) (cf p.2)) :=
    fun m n => ((hV m).meas n).comp ((hcm.comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun t L => ⨆ m, V m (c t) L, hC, fun t L => ?_, fun t L => ?_, fun t L L' => ?_,
    fun t L L' => ?_, fun L => ?_, fun n => ?_, ?_, fun t ht ht1 k x => ?_⟩
  · exact ge_of_tendsto' (hl t L) fun m => (hV m).nonneg _ L
  · exact le_of_tendsto' (hl t L) fun m => (hV m).le_card _ L
  · exact le_of_tendsto_of_tendsto' (hl t _) ((hl t L).add (hl t L')) fun m => (hV m).sub _ L L'
  · exact le_of_tendsto_of_tendsto' (hl t _) (hl t _) fun m => (hV m).mono _ L L'
  · refine tendsto_nhds_unique (hl 0 L) ?_
    have h1 : Tendsto (fun m => ∑ k ∈ Finset.range L.card, (1 - ε m) ^ k) atTop
        (𝓝 (∑ k ∈ Finset.range L.card, (1 - 0 : ℝ) ^ k)) :=
      tendsto_finsetSum _ fun k _ => (hε.const_sub 1).pow k
    simp only [hc 0 le_rfl zero_le_one, (hV _).zero]
    simpa using h1
  · exact measurable_of_tendsto_metrizable (fun m => hWm m n)
      (tendsto_pi_nhds.2 fun p => hl p.1 (cf p.2))
  · refine uco_hier_lim (V := fun m t L => V m (c t) L) (K := fun n => (n : ℝ)) (fun m => ?_) hWm
      (fun m s L => uco_abs (hV m) (c s) L) hl
    exact uco_clamp hc (hV m).hier
  · refine le_of_tendsto' (hl t _) fun m => ?_
    rw [hc t ht.le ht1]
    exact (hV m).rep t ht ht1 k x

private theorem exists_U : ∃ (U : ℝ → Multiset ℝ → ℝ) (CU : ℝ), IsU U CU := by
  obtain ⟨C, hC, h⟩ := uco_ex
  have he : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 1) := fun m => by positivity
  have he1 : ∀ m : ℕ, 1 / ((m : ℝ) + 1) ≤ 1 := fun m => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  choose V hV using fun m : ℕ => h _ (he m) (he1 m)
  obtain ⟨U, hU⟩ := uco_lim hC hV tendsto_one_div_add_atTop_nhds_zero_nat
    (fun t h0 h1 L m m' hmm => uco_anti (hV m') (hV m)
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmm))
      (he1 m) t h0 h1 L)
  exact ⟨U, C, hU⟩

/-! ### Existence with the jump -/

/-- clamp to `[0, 1]` -/
private noncomputable def ex2_c (z : ℝ) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one z
/-- regularised drift: powers above `m + 1` (and the jump at `1`) are replaced by `z ^ (m + 1)` -/
private noncomputable def ex2_b (b : ℕ → ℝ) (binf : ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  (∑' k, b k * ex2_c z ^ min k (m + 1)) + binf * ex2_c z ^ (m + 1)

private lemma ex2_c_mem (z : ℝ) : ex2_c z ∈ Icc (0 : ℝ) 1 :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one z).2
private lemma ex2_c_eq {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : ex2_c z = z := by
  rw [ex2_c, Set.projIcc_of_mem zero_le_one hz]
private lemma ex2_pow {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (n : ℕ) : |z ^ n| ≤ 1 := by
  rw [abs_of_nonneg (pow_nonneg hz.1 n)]; exact pow_le_one₀ hz.1 hz.2
private lemma ex2_mul {a z : ℝ} (hz : |z| ≤ 1) : ‖a * z‖ ≤ |a| := by
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hz
private lemma ex2_summ {b : ℕ → ℝ} (hs : Summable b) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (e : ℕ → ℕ) :
    Summable fun k => b k * z ^ e k :=
  Summable.of_norm_bounded hs.abs fun _ => ex2_mul (ex2_pow hz _)
private lemma ex2_b_cont {b : ℕ → ℝ} (hs : Summable b) (binf : ℝ) (m : ℕ) :
    Continuous (ex2_b b binf m) := by
  have hc : Continuous ex2_c := continuous_subtype_val.comp continuous_projIcc
  unfold ex2_b
  exact (continuous_tsum (fun k => continuous_const.mul (hc.pow (min k (m + 1)))) hs.abs
    fun k z => ex2_mul (ex2_pow (ex2_c_mem z) _)).add (continuous_const.mul (hc.pow (m + 1)))
private lemma ex2_b_bdd {b : ℕ → ℝ} (hs : Summable b) (binf : ℝ) (m : ℕ) (z : ℝ) :
    |ex2_b b binf m z| ≤ (∑' k, |b k|) + |binf| := by
  refine (abs_add_le _ _).trans (add_le_add ?_ (ex2_mul (ex2_pow (ex2_c_mem z) _)))
  exact tsum_of_norm_bounded hs.abs.hasSum fun k => ex2_mul (ex2_pow (ex2_c_mem z) _)
private lemma ex2_b_zero {b : ℕ → ℝ} (binf : ℝ) (m : ℕ) : ex2_b b binf m 0 = drift b binf 0 := by
  have h0 : ex2_c 0 = 0 := ex2_c_eq ⟨le_rfl, zero_le_one⟩
  rw [ex2_b, h0, drift, driftSeries, tsum_eq_single 0, tsum_eq_single 0]
  · simp
  · intro k hk; simp [hk]
  · intro k hk; simp [hk]
private lemma ex2_b_one {b : ℕ → ℝ} (binf : ℝ) (m : ℕ) : ex2_b b binf m 1 = drift b binf 1 := by
  have h0 : ex2_c 1 = 1 := ex2_c_eq ⟨zero_le_one, le_rfl⟩
  simp [ex2_b, h0, drift, driftSeries]
private lemma ex2_b_lim {b : ℕ → ℝ} (hs : Summable b) (binf : ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun m => ex2_b b binf m z) atTop (𝓝 (drift b binf z)) := by
  simp only [ex2_b, ex2_c_eq hz]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)
  · refine tendsto_tsum_of_dominated_convergence hs.abs (fun k => ?_)
      (Eventually.of_forall fun m k => ex2_mul (ex2_pow hz _))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with m hm
    rw [min_eq_left (by omega)]
  · by_cases h : z = 1
    · simp [h]
    · simp only [h, ite_false]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one hz.1 (lt_of_le_of_ne hz.2 h)).comp
        (tendsto_add_atTop_nat 1)
private lemma ex2_pow_lip {z y : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    |z ^ n - y ^ n| ≤ n * |z - y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : z ^ (n + 1) - y ^ (n + 1) = z * (z ^ n - y ^ n) + (z - y) * y ^ n := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hz.1]
    have h1 : z * |z ^ n - y ^ n| ≤ n * |z - y| :=
      (mul_le_of_le_one_left (abs_nonneg _) hz.2).trans ih
    have h2 : |z - y| * |y ^ n| ≤ |z - y| := mul_le_of_le_one_right (abs_nonneg _) (ex2_pow hy n)
    push_cast; linarith
private lemma ex2_b_lip {b : ℕ → ℝ} (hs : Summable b) (binf : ℝ) (m : ℕ) {z y : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |ex2_b b binf m z - ex2_b b binf m y| ≤
      (((∑' k, |b k|) + |binf|) * (m + 1 : ℕ)) * |z - y| := by
  have key : ∀ k n, n ≤ m + 1 → ‖b k * (z ^ n - y ^ n)‖ ≤ |b k| * ((m + 1 : ℕ) * |z - y|) := by
    intro k n hn
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left ((ex2_pow_lip hz hy n).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (abs_nonneg _))) (abs_nonneg _)
  have h2 : |binf * z ^ (m + 1) - binf * y ^ (m + 1)| ≤ |binf| * ((m + 1 : ℕ) * |z - y|) := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (ex2_pow_lip hz hy _) (abs_nonneg _)
  have h1 : |(∑' k, b k * z ^ min k (m + 1)) - ∑' k, b k * y ^ min k (m + 1)| ≤
      (∑' k, |b k|) * ((m + 1 : ℕ) * |z - y|) := by
    rw [← (ex2_summ hs hz _).tsum_sub (ex2_summ hs hy _)]
    refine tsum_of_norm_bounded (E := ℝ) (hs.abs.hasSum.mul_right _) fun k => ?_
    rw [← mul_sub]; exact key k _ (min_le_right _ _)
  simp only [ex2_b, ex2_c_eq hz, ex2_c_eq hy]
  rw [add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
private lemma ex2_b_diff {b : ℕ → ℝ} (hs : Summable b) (binf : ℝ) {j m : ℕ} (hjm : j ≤ m) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) : |ex2_b b binf m z - ex2_b b binf j z| ≤
      ((∑' k, |b k|) + |binf|) * (z ^ (j + 1) - z ^ (m + 1)) := by
  have an : ∀ {i k : ℕ}, i ≤ k → z ^ k ≤ z ^ i := fun h => pow_le_pow_of_le_one hz.1 hz.2 h
  have h2 : |binf * z ^ (m + 1) - binf * z ^ (j + 1)| ≤ |binf| * (z ^ (j + 1) - z ^ (m + 1)) := by
    rw [← mul_sub, abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (an (by omega)))]
  have h1 : |(∑' k, b k * z ^ min k (m + 1)) - ∑' k, b k * z ^ min k (j + 1)| ≤
      (∑' k, |b k|) * (z ^ (j + 1) - z ^ (m + 1)) := by
    rw [← (ex2_summ hs hz _).tsum_sub (ex2_summ hs hz _)]
    refine tsum_of_norm_bounded (E := ℝ) (hs.abs.hasSum.mul_right _) fun k => ?_
    rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases le_total k (j + 1) with h | h
    · rw [min_eq_left h, min_eq_left (by omega), sub_self, abs_zero]
      exact sub_nonneg.2 (an (by omega))
    · rw [min_eq_right h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (an (by omega)))]
      exact sub_le_sub_left (an (min_le_right _ _)) _
  simp only [ex2_b, ex2_c_eq hz]
  rw [add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private noncomputable def ex2_K (t : ℝ≥0) (x : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (0 : ℝ) t ×ˢ univ)).withDensity
    fun p => ((heatKernel (t - p.1) (x - p.2)).toNNReal : ℝ≥0∞)
private lemma ex2_K_dens (t : ℝ≥0) (x : ℝ) :
    Measurable fun p : ℝ × ℝ => (heatKernel (t - p.1) (x - p.2)).toNNReal :=
  (hk_meas.comp ((measurable_const.sub measurable_fst).prodMk
    (measurable_const.sub measurable_snd))).real_toNNReal
private lemma ex2_dr {Ω : Type*} (B : ℝ → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ) (t : ℝ≥0) (x : ℝ) (ω : Ω) :
    dr B u t x ω = ∫ p, B (u p.1.toNNReal p.2 ω) ∂(ex2_K t x) := by
  rw [dr, ex2_K, integral_withDensity_eq_integral_smul (ex2_K_dens t x)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (hk_nonneg _ _), smul_eq_mul]
private lemma ex2_K_fin (t : ℝ≥0) (x : ℝ) : IsFiniteMeasure (ex2_K t x) := by
  refine ⟨?_⟩
  rw [ex2_K, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.volume_eq_prod,
    ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ (ex2_K_dens t x).coe_nnreal_ennreal.aemeasurable]
  have h : ∀ s : ℝ, ∫⁻ y, ((heatKernel (t - s) (x - y)).toNNReal : ℝ≥0∞) ≤ 2 := by
    intro s
    have h1 := ofReal_integral_eq_lintegral_ofReal (hk_integrable (t - s) x)
      (Eventually.of_forall fun y => hk_nonneg _ _)
    refine (le_of_eq h1.symm).trans ?_
    rcases lt_or_ge 0 ((t : ℝ) - s) with h | h
    · rw [hk_integral h]; simp
    · have h2 : ∀ y, heatKernel (t - s) (x - y) = 0 := fun y => by
        rw [heatKernel, Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
          (by positivity) h)]
        simp
      simp [h2]
  refine (lintegral_mono h).trans_lt ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
  exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
private lemma ex2_K_pos (t : ℝ≥0) (x : ℝ) : ∀ᵐ p ∂(ex2_K t x), 0 < p.1 :=
  (withDensity_absolutelyContinuous _ _).ae_le
    ((ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun _ hp => hp.1.1)

private lemma ex2_int {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {g : α → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ a, |g a| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC)
private lemma ex2_sq {Ω : Type*} [MeasurableSpace Ω] {κ : Measure (ℝ × ℝ)} [IsFiniteMeasure κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {v : ℝ × ℝ → Ω → ℝ}
    (hv : Measurable fun q : (ℝ × ℝ) × Ω => v q.1 q.2) (hvm : ∀ p ω, v p ω ∈ Icc (0 : ℝ) 1)
    {β₁ β₂ : ℝ → ℝ} (h1 : Measurable β₁) (h2 : Measurable β₂) {Cb : ℝ}
    (hb1 : ∀ z, |β₁ z| ≤ Cb) (hb2 : ∀ z, |β₂ z| ≤ Cb) {j m : ℕ} (hjm : j ≤ m)
    (hd : ∀ z ∈ Icc (0 : ℝ) 1, |β₁ z - β₂ z| ≤ Cb * (z ^ (j + 1) - z ^ (m + 1))) :
    ∫ ω, ((∫ p, β₁ (v p ω) ∂κ) - ∫ p, β₂ (v p ω) ∂κ) ^ 2 ∂P ≤
      Cb ^ 2 * κ.real univ * ∫ p, (∫ ω, (v p ω ^ (j + 1) - v p ω ^ (m + 1)) ∂P) ∂κ := by
  have hvω : ∀ ω, Measurable fun p => v p ω := fun ω =>
    hv.comp (measurable_id.prodMk measurable_const)
  have hw : ∀ p ω, v p ω ^ (j + 1) - v p ω ^ (m + 1) ∈ Icc (0 : ℝ) 1 := fun p ω =>
    ⟨sub_nonneg.2 (pow_le_pow_of_le_one (hvm p ω).1 (hvm p ω).2 (by omega)),
      (sub_le_self _ (pow_nonneg (hvm p ω).1 _)).trans (pow_le_one₀ (hvm p ω).1 (hvm p ω).2)⟩
  have hwa : ∀ p ω, |v p ω ^ (j + 1) - v p ω ^ (m + 1)| ≤ 1 := fun p ω => by
    rw [abs_of_nonneg (hw p ω).1]; exact (hw p ω).2
  have hwi : Integrable (fun q : (ℝ × ℝ) × Ω => v q.1 q.2 ^ (j + 1) - v q.1 q.2 ^ (m + 1))
      (κ.prod P) := ex2_int ((hv.pow_const _).sub (hv.pow_const _)) fun q => hwa q.1 q.2
  rw [integral_integral_swap hwi, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
    (hwi.integral_prod_right.const_mul _) (Eventually.of_forall fun ω => ?_)
  have hiw : Integrable (fun p => v p ω ^ (j + 1) - v p ω ^ (m + 1)) κ :=
    ex2_int (((hvω ω).pow_const _).sub ((hvω ω).pow_const _)) fun p => hwa p ω
  have hI0 : 0 ≤ ∫ p, (v p ω ^ (j + 1) - v p ω ^ (m + 1)) ∂κ := integral_nonneg fun p => (hw p ω).1
  have hI1 : ∫ p, (v p ω ^ (j + 1) - v p ω ^ (m + 1)) ∂κ ≤ κ.real univ := by
    refine (integral_mono hiw (integrable_const 1) fun p => (hw p ω).2).trans ?_
    simp
  have hD : |(∫ p, β₁ (v p ω) ∂κ) - ∫ p, β₂ (v p ω) ∂κ| ≤
      Cb * ∫ p, (v p ω ^ (j + 1) - v p ω ^ (m + 1)) ∂κ := by
    have i1 : Integrable (fun p => β₁ (v p ω)) κ := ex2_int (h1.comp (hvω ω)) fun p => hb1 _
    have i2 : Integrable (fun p => β₂ (v p ω)) κ := ex2_int (h2.comp (hvω ω)) fun p => hb2 _
    rw [← integral_sub i1 i2, ← integral_const_mul]
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hiw.const_mul _)
      (Eventually.of_forall fun p => hd _ (hvm p ω))
  have := sq_le_sq' (by linarith [abs_nonneg ((∫ p, β₁ (v p ω) ∂κ) - ∫ p, β₂ (v p ω) ∂κ)]) hD
  rw [sq_abs] at this
  refine this.trans ?_
  have h3 := mul_le_mul_of_nonneg_left hI1 (mul_nonneg (sq_nonneg Cb) hI0)
  nlinarith [h3]

private noncomputable def ex2_S (U : ℝ → Multiset ℝ → ℝ) (η y : ℝ) : ℝ :=
  ⨆ k : ℕ, U η (Multiset.replicate k y)
private noncomputable def ex2_G (U : ℝ → Multiset ℝ → ℝ) (c : ℝ) (i j : ℕ) (p : ℝ × ℝ) : ℝ :=
  if p.1 < 1 / ((i : ℝ) + 1) then 1 else
    (ex2_S U (1 / ((i : ℝ) + 1)) p.2 - U (1 / ((i : ℝ) + 1)) (Multiset.replicate (j + 1) p.2)) +
      c * Real.sqrt (1 / ((i : ℝ) + 1))
private lemma ex2_rep (k : ℕ) (y : ℝ) : cf (fun _ : Fin k => y) = Multiset.replicate k y := by
  simp [cf, Multiset.map_const']
section
variable {U : ℝ → Multiset ℝ → ℝ} {CU : ℝ}
private lemma ex2_mono (hU : IsU U CU) (η y : ℝ) :
    Monotone fun k : ℕ => U η (Multiset.replicate k y) := by
  intro a b hab
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  simp only [Multiset.replicate_add]
  exact hU.mono _ _ _
private lemma ex2_bd (hU : IsU U CU) {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) (y : ℝ) :
    BddAbove (range fun k : ℕ => U η (Multiset.replicate k y)) :=
  ⟨CU / Real.sqrt η, by rintro _ ⟨k, rfl⟩; exact hU.rep η h0 h1 k y⟩
private lemma ex2_Slim (hU : IsU U CU) {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) (y : ℝ) :
    Tendsto (fun k : ℕ => U η (Multiset.replicate k y)) atTop (𝓝 (ex2_S U η y)) :=
  tendsto_atTop_ciSup (ex2_mono hU η y) (ex2_bd hU h0 h1 y)
private lemma ex2_Um (hU : IsU U CU) (η : ℝ) (k : ℕ) :
    Measurable fun y : ℝ => U η (Multiset.replicate k y) := by
  have := (hU.meas k).comp (by fun_prop : Measurable fun y : ℝ => (η, fun _ : Fin k => y))
  simpa only [Function.comp_def, ex2_rep, id] using this
private lemma ex2_Gm (hU : IsU U CU) (c : ℝ) (i j : ℕ) : Measurable (ex2_G U c i j) := by
  have h0 : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
  have h1 : 1 / ((i : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hS : Measurable (ex2_S U (1 / ((i : ℝ) + 1))) :=
    measurable_of_tendsto_metrizable (fun k => ex2_Um hU _ k)
      (tendsto_pi_nhds.2 fun y => ex2_Slim hU h0 h1 y)
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const
    (((hS.comp measurable_snd).sub ((ex2_Um hU _ _).comp measurable_snd)).add_const _)
private lemma ex2_Gb (hU : IsU U CU) {c : ℝ} (hc : 0 ≤ c) (i j : ℕ) (p : ℝ × ℝ) :
    |ex2_G U c i j p| ≤ 1 + CU / Real.sqrt (1 / ((i : ℝ) + 1)) + c := by
  have h0 : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
  have h1 : 1 / ((i : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hC : 0 ≤ CU / Real.sqrt (1 / ((i : ℝ) + 1)) := div_nonneg hU.C_nonneg (Real.sqrt_nonneg _)
  have hs1 : Real.sqrt (1 / ((i : ℝ) + 1)) ≤ 1 := Real.sqrt_le_one.2 h1
  have hs0 := Real.sqrt_nonneg (1 / ((i : ℝ) + 1))
  have a1 : U (1 / ((i : ℝ) + 1)) (Multiset.replicate (j + 1) p.2) ≤ ex2_S U _ p.2 :=
    le_ciSup (ex2_bd hU h0 h1 p.2) (j + 1)
  have a2 : ex2_S U (1 / ((i : ℝ) + 1)) p.2 ≤ CU / Real.sqrt (1 / ((i : ℝ) + 1)) :=
    ciSup_le fun k => hU.rep _ h0 h1 k p.2
  have a3 := hU.nonneg (1 / ((i : ℝ) + 1)) (Multiset.replicate (j + 1) p.2)
  have a4 : c * Real.sqrt (1 / ((i : ℝ) + 1)) ≤ c := mul_le_of_le_one_right hc hs1
  have a5 := mul_nonneg hc hs0
  rw [ex2_G]
  split_ifs
  · rw [abs_one]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith
private lemma ex2_small (hU : IsU U CU) {c : ℝ} (hc : 0 ≤ c) {κ : Measure (ℝ × ℝ)}
    [IsFiniteMeasure κ] (hκ : ∀ᵐ p ∂κ, 0 < p.1) {ε : ℝ} (hε : 0 < ε) :
    ∃ i J : ℕ, ∀ j, J ≤ j → ∫ p, ex2_G U c i j p ∂κ ≤ ε := by
  set H : ℕ → ℝ × ℝ → ℝ := fun i p =>
    if p.1 < 1 / ((i : ℝ) + 1) then 1 else c * Real.sqrt (1 / ((i : ℝ) + 1)) with hH
  have hl : ∀ i, Tendsto (fun j => ∫ p, ex2_G U c i j p ∂κ) atTop (𝓝 (∫ p, H i p ∂κ)) := by
    intro i
    have h0 : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    have h1 : 1 / ((i : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    refine tendsto_integral_of_dominated_convergence _
      (fun j => (ex2_Gm hU c i j).aestronglyMeasurable) (integrable_const _)
      (fun j => Eventually.of_forall (ex2_Gb hU hc i j)) (Eventually.of_forall fun p => ?_)
    simp only [ex2_G, hH]
    split_ifs
    · exact tendsto_const_nhds
    · have := ((ex2_Slim hU h0 h1 p.2).comp (tendsto_add_atTop_nat 1)).const_sub
        (ex2_S U (1 / ((i : ℝ) + 1)) p.2)
      simpa using this.add_const (c * Real.sqrt (1 / ((i : ℝ) + 1)))
  have hs : Tendsto (fun i : ℕ => c * Real.sqrt (1 / ((i : ℝ) + 1))) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using this.const_mul c
  have hH0 : Tendsto (fun i => ∫ p, H i p ∂κ) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ p, (0 : ℝ) ∂κ by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1 + c)
      (fun i => (Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const
        measurable_const).aestronglyMeasurable) (integrable_const _)
      (fun i => Eventually.of_forall fun p => ?_) (hκ.mono fun p hp => ?_)
    · have h1 : 1 / ((i : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      have h2 : c * Real.sqrt (1 / ((i : ℝ) + 1)) ≤ c :=
        mul_le_of_le_one_right hc (Real.sqrt_le_one.2 h1)
      have h3 := mul_nonneg hc (Real.sqrt_nonneg (1 / ((i : ℝ) + 1)))
      simp only [hH, Real.norm_eq_abs]
      split_ifs
      · rw [abs_one]; linarith
      · rw [abs_of_nonneg h3]; linarith
    · refine hs.congr' ?_
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (gt_mem_nhds hp)] with i hi
      simp only [hH, ite_eq_right (not_lt.2 hi.le)]
  obtain ⟨i, hi⟩ := (hH0.eventually (gt_mem_nhds hε)).exists
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((hl i).eventually (gt_mem_nhds hi))
  exact ⟨i, J, fun j hj => (hJ j hj).le⟩
end

private lemma ex2_eta (A : ℕ → ℕ → ℝ) {K : ℝ} (hK : ∀ j m, j ≤ m → A j m ≤ K)
    (h0 : ∀ j m, 0 ≤ A j m) (h : ∀ ε, 0 < ε → ∃ J, ∀ j m, J ≤ j → j ≤ m → A j m ≤ ε) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ j m, j ≤ m → A j m ≤ η j := by
  have hb : ∀ j, BddAbove (range fun m => A j (j + m)) := fun j =>
    ⟨K, by rintro _ ⟨m, rfl⟩; exact hK _ _ (by omega)⟩
  refine ⟨fun j => ⨆ m, A j (j + m), ?_, fun j m hjm => ?_⟩
  · refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨J, hJ⟩ := h (ε / 2) (by linarith)
    refine ⟨J, fun j hj => ?_⟩
    have h1 : ⨆ m, A j (j + m) ≤ ε / 2 := ciSup_le fun m => hJ _ _ hj (by omega)
    have h2 : 0 ≤ ⨆ m, A j (j + m) := (h0 j (j + 0)).trans (le_ciSup (hb j) 0)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h2]; linarith
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hjm
    exact le_ciSup (hb j) c

section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : Set (ℝ × ℝ) → Ω → ℝ} {u : ℝ≥0 → ℝ → Ω → ℝ} {B f : ℝ → ℝ}
private lemma ex2_vm (h : Mild B f P F W u) :
    Measurable fun q : (ℝ × ℝ) × Ω => u q.1.1.toNNReal q.1.2 q.2 :=
  (field_meas (fun t x => (h.adapted t x).mono (F.le t) le_rfl) h.cont).comp
    (((measurable_fst.comp measurable_fst).real_toNNReal.prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
private lemma ex2_drm (h : Mild B f P F W u) {β : ℝ → ℝ} (hβ : Measurable β) (t : ℝ≥0) (x : ℝ) :
    Measurable (dr β u t x) := by
  have := ex2_K_fin t x
  have : dr β u t x = fun ω => ∫ p, β (u p.1.toNNReal p.2 ω) ∂(ex2_K t x) :=
    funext fun ω => ex2_dr β u t x ω
  rw [this]
  have h2 : StronglyMeasurable
      (Function.uncurry fun (ω : Ω) (p : ℝ × ℝ) => β (u p.1.toNNReal p.2 ω)) :=
    ((hβ.comp (ex2_vm h)).comp measurable_swap).stronglyMeasurable
  exact h2.integral_prod_right.measurable
omit mΩ in
private lemma ex2_drb {β : ℝ → ℝ} {C : ℝ} (hβ : ∀ z, |β z| ≤ C) (t : ℝ≥0) (x : ℝ) (ω : Ω) :
    |dr β u t x ω| ≤ C * (ex2_K t x).real univ := by
  have := ex2_K_fin t x
  rw [ex2_dr, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun p => ?_)
  exact hβ _
private lemma ex2_Em (hW : IsWhiteNoise F P W) (E : WalshElementary F) :
    Measurable (E.integral W) := by
  refine Finset.measurable_sum _ fun j _ => ?_
  refine ((E.coeffMeas j).measurable.mono (F.le _) le_rfl).mul
    (hW.1 _ ⟨measurableSet_Ioc.prod (E.spatialMeas j), ?_⟩)
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (E.spatialFin j)
/-- choice of the elementary integrand for one solution -/
private lemma ex2_elem (hB : Measurable B) (h : Mild B f P F W u)
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) (x : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ E : WalshElementary F,
      (∫⁻ ω, ∫⁻ p, ENNReal.ofReal ((E.toProcess p ω - noiseIntegrand u t x p ω) ^ 2) ∂volume ∂P
        ≤ ENNReal.ofReal δ) ∧
      Integrable (fun ω => (u t x ω - ha t f x - dr B u t x ω - E.integral W ω) ^ 2) P ∧
      ∫ ω, (u t x ω - ha t f x - dr B u t x ω - E.integral W ω) ^ 2 ∂P ≤ δ := by
  obtain ⟨Z, ⟨E, h1, h2⟩, hZ⟩ := h.eq t x ht
  have hδ' : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.2 hδ
  obtain ⟨n, hn1, hn2⟩ := ((h1.eventually (gt_mem_nhds hδ')).and
    (h2.eventually (gt_mem_nhds hδ'))).exists
  have hhf : heatFlow f t x = ha t f x := by rw [ha, ite_eq_right ht.ne']; rfl
  have hm : Measurable fun ω => (u t x ω - ha t f x - dr B u t x ω - (E n).integral W ω) ^ 2 :=
    ((((h.adapted t x).mono (F.le t) le_rfl).sub_const _).sub (ex2_drm h hB t x)).sub
      (ex2_Em h.wn (E n)) |>.pow_const _
  have hl : ∫⁻ ω, ENNReal.ofReal ((u t x ω - ha t f x - dr B u t x ω - (E n).integral W ω) ^ 2) ∂P
      ≤ ENNReal.ofReal δ := by
    refine le_trans (le_of_eq (lintegral_congr_ae (hZ.mono fun ω hω => ?_))) hn2.le
    simp only [hω, hhf]; congr 1; ring
  refine ⟨E n, hn1.le, ⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg _)]
    exact hl.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg _)
      hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hδ.le hl
end

private lemma ex2_young {a b θ : ℝ} (hθ : 0 < θ) :
    (a + b) ^ 2 ≤ (1 + θ) * a ^ 2 + (1 + 1 / θ) * b ^ 2 := by
  have h : 0 ≤ (θ * a - b) ^ 2 / θ := by positivity
  have e : (θ * a - b) ^ 2 / θ = θ * a ^ 2 - 2 * a * b + 1 / θ * b ^ 2 := by field_simp; ring
  nlinarith

private lemma ex2_gapE {U : ℝ → Multiset ℝ → ℝ} {CU : ℝ} (hU : IsU U CU) {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {B f : ℝ → ℝ} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {W : Set (ℝ × ℝ) → Ω → ℝ} {u : ℝ≥0 → ℝ → Ω → ℝ} (hB : Measurable B) {C : ℝ}
    (hBb : ∀ z, |B z| ≤ C) (hf : Continuous f) (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (h : Mild B f P F W u) {j m : ℕ} (hjm : j ≤ m) (i : ℕ) (p : ℝ × ℝ) :
    ∫ ω, (u p.1.toNNReal p.2 ω ^ (j + 1) - u p.1.toNNReal p.2 ω ^ (m + 1)) ∂P ≤
      ex2_G U (4 * CU * C) i j p := by
  have := h.prob
  have h0 : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
  have h1 : 1 / ((i : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  rw [ex2_G]
  split_ifs with hp
  · have hv := h.mem p.1.toNNReal p.2
    refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => ?_) (integrable_const (1 : ℝ))
      (Eventually.of_forall fun ω => ?_)).trans (by simp)
    · exact sub_nonneg.2 (pow_le_pow_of_le_one (hv ω).1 (hv ω).2 (by omega))
    · exact (sub_le_self _ (pow_nonneg (hv ω).1 _)).trans (pow_le_one₀ (hv ω).1 (hv ω).2)
  · have := gap hU hB (fun z _ => hBb z) (sol_of_mild hB (fun z _ => hBb z) hf hfm h)
      p.1.toNNReal (1 / ((i : ℝ) + 1)) h0 h1 ((not_lt.1 hp).trans (Real.le_coe_toNNReal _)) p.2
      (j + 1) (m + 1) (by omega)
    refine this.trans (add_le_add_left (sub_le_sub_right ?_ _) _)
    exact le_ciSup (ex2_bd hU h0 h1 p.2) (m + 1)

private lemma ex2_PL {b : ℕ → ℝ} {binf : ℝ} (hs : Summable b) {f : ℝ → ℝ} (hf : Continuous f)
    (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1) {w : Set (ℝ × ℝ) → (ℕ → ℝ) → ℝ} {Ω : ℕ → Type}
    [mΩ : ∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {F : ∀ n, Filtration ℝ≥0 (mΩ n)}
    {ξ : ∀ n, Ω n → ℕ → ℝ} {u : ∀ n, ℝ≥0 → ℝ → Ω n → ℝ}
    (hM : ∀ n, Mild (ex2_b b binf n) f (P n) (F n) (fun A ω => w A (ξ n ω)) (u n)) :
    PL w f (ex2_b b binf) P F ξ u := by
  intro t x ht
  obtain ⟨U, CU, hU⟩ := exists_U
  have := ex2_K_fin t x
  have := fun n => (hM n).prob
  set Cb : ℝ := (∑' k, |b k|) + |binf| with hCb
  have hCb0 : 0 ≤ Cb := add_nonneg (tsum_nonneg fun k => abs_nonneg _) (abs_nonneg _)
  have hβm : ∀ m, Measurable (ex2_b b binf m) := fun m => (ex2_b_cont hs binf m).measurable
  have hβb : ∀ m z, |ex2_b b binf m z| ≤ Cb := ex2_b_bdd hs binf
  set L : ℝ := (ex2_K t x).real univ with hL
  have hL0 : 0 ≤ L := measureReal_nonneg
  set A : ℕ → ℕ → ℝ := fun j m => ∫ ω, (dr (ex2_b b binf m) (u m) t x ω -
    dr (ex2_b b binf j) (u m) t x ω) ^ 2 ∂(P m) with hA
  have hDb : ∀ j m ω, (dr (ex2_b b binf m) (u m) t x ω - dr (ex2_b b binf j) (u m) t x ω) ^ 2 ≤
      (2 * (Cb * L)) ^ 2 := by
    intro j m ω
    have h1 := abs_le.1 (ex2_drb (u := u m) (hβb m) t x ω)
    have h2 := abs_le.1 (ex2_drb (u := u m) (hβb j) t x ω)
    exact sq_le_sq' (by linarith [h1.1, h2.2]) (by linarith [h1.2, h2.1])
  have hDi : ∀ j m, Integrable (fun ω => (dr (ex2_b b binf m) (u m) t x ω -
      dr (ex2_b b binf j) (u m) t x ω) ^ 2) (P m) := fun j m =>
    ex2_int (((ex2_drm (hM m) (hβm m) t x).sub (ex2_drm (hM m) (hβm j) t x)).pow_const _)
      fun ω => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact hDb j m ω
  have hAK : ∀ j m, A j m ≤ (2 * (Cb * L)) ^ 2 := fun j m =>
    (integral_mono (hDi j m) (integrable_const _) (hDb j m)).trans (by simp)
  have hA0 : ∀ j m, 0 ≤ A j m := fun j m => integral_nonneg fun ω => sq_nonneg _
  have hAG : ∀ i j m, j ≤ m →
      A j m ≤ Cb ^ 2 * L * ∫ p, ex2_G U (4 * CU * Cb) i j p ∂(ex2_K t x) := by
    intro i j m hjm
    have h1 := ex2_sq (κ := ex2_K t x) (P := P m)
      (v := fun p ω => u m p.1.toNNReal p.2 ω) (ex2_vm (hM m)) (fun p ω => (hM m).mem _ _ ω)
      (hβm m) (hβm j) (hβb m) (hβb j) hjm (fun z hz => ex2_b_diff hs binf hjm hz)
    simp only [hA, ex2_dr]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) hL0))
    refine integral_mono_of_nonneg (Eventually.of_forall fun p => integral_nonneg fun ω => ?_)
      (ex2_int (ex2_Gm hU _ i j) (ex2_Gb hU (by have := hU.C_nonneg; positivity) i j))
      (Eventually.of_forall fun p => ex2_gapE hU (hβm m) (hβb m) hf hfm (hM m) hjm i p)
    have hv := (hM m).mem p.1.toNNReal p.2 ω
    exact sub_nonneg.2 (pow_le_pow_of_le_one hv.1 hv.2 (by omega))
  obtain ⟨η, hη, hAη⟩ := ex2_eta A (fun j m _ => hAK j m) hA0 (by
    intro ε hε
    obtain ⟨i, J, hJ⟩ := ex2_small hU (c := 4 * CU * Cb) (by have := hU.C_nonneg; positivity)
      (ex2_K_pos t x) (κ := ex2_K t x) (ε := ε / (Cb ^ 2 * L + 1)) (by positivity)
    refine ⟨J, fun j m hj hjm => (hAG i j m hjm).trans ?_⟩
    refine (mul_le_mul_of_nonneg_left (hJ j hj) (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg Cb) hL0])
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose E hE1 hE2 hE3 using fun n => ex2_elem (hβm n) (hM n) t ht x (hδ n)
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨E, η, hη, ?_, fun j ε hε => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => bot_le) hE1
    simpa using ENNReal.tendsto_ofReal h0
  · set K : ℝ := (2 * (Cb * L)) ^ 2 with hK
    have hK0 : 0 ≤ K := sq_nonneg _
    set θ : ℝ := ε / (2 * (K + 1)) with hθ
    have hθ0 : 0 < θ := by positivity
    have hθK : θ * K ≤ ε / 2 := by
      rw [hθ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have hlim : Tendsto (fun n : ℕ => (1 + 1 / θ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using h0.const_mul (1 + 1 / θ)
    filter_upwards [eventually_ge_atTop j,
      hlim.eventually (gt_mem_nhds (half_pos hε))] with n hn hn2
    have hstep : ∫ ω, (u n t x ω - ha t f x - dr (ex2_b b binf j) (u n) t x ω
        - (E n).integral (fun A ω => w A (ξ n ω)) ω) ^ 2 ∂(P n) ≤
        (1 + θ) * A j n + (1 + 1 / θ) * (1 / ((n : ℝ) + 1)) := by
      have hi1 := (hDi j n).const_mul (1 + θ)
      have hi2 := (hE2 n).const_mul (1 + 1 / θ)
      refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _) (hi1.add hi2)
        (Eventually.of_forall fun ω => ?_)).trans ?_
      · refine le_trans (le_of_eq ?_) (ex2_young hθ0)
        congr 1; ring
      · simp only [Pi.add_apply]
        rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
        have : 0 ≤ 1 + 1 / θ := by positivity
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hE3 n) this) _
    have h1 := hAη j n hn
    have h2 := mul_le_mul_of_nonneg_left (hAK j n) hθ0.le
    linarith

private theorem ex2 {b : ℕ → ℝ} {binf : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hfm : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hsum : Summable b) (hb0 : 0 ≤ drift b binf 0) (hb1 : drift b binf 1 ≤ 0) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
      (W : Set (ℝ × ℝ) → Ω → ℝ) (u : ℝ≥0 → ℝ → Ω → ℝ), Mild (drift b binf) f P F W u := by
  obtain ⟨w, hw⟩ := exists_wn
  obtain ⟨C, hC⟩ := ex1 hw ((∑' k, |b k|) + |binf|)
  choose Ω m P F ξ u hA hM using fun n => hC f hf hfm (ex2_b b binf n) _ (ex2_b_cont hsum binf n)
    (fun z hz y hy => ex2_b_lip hsum binf n hz hy) ((ex2_b_zero binf n).symm ▸ hb0)
    ((ex2_b_one binf n).symm ▸ hb1) (fun z _ => ex2_b_bdd hsum binf n z)
  obtain ⟨Ω', m', P', F', ξ', u', _, h⟩ := lim hw hf hfm C (fun _ => 0) tendsto_const_nhds
    (fun _ => le_rfl) (drift b binf) (ex2_b b binf) _ (drift_meas binf hsum) (ex2_b_cont hsum binf)
    (fun j z _ => ex2_b_bdd hsum binf j z) (fun z hz => ex2_b_lim hsum binf hz) Ω P F ξ u hA
    (ex2_PL hsum hf hfm hM)
  exact ⟨Ω', m', P', F', _, u', h⟩

end Domains.Biology.WrightFisherSPDE

public section

namespace WantedExt.Biology.WrightFisherSPDEWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open Domains.Biology.WrightFisherSPDE

/-- **Weak well-posedness of the Wright–Fisher SPDE with irregular drift.** Let
`f ∈ C(ℝ, [0, 1])` and let the drift `b(z) = ∑ k, b k * z ^ k + binf * 𝟙_{1}(z)` satisfy
`b(0) ≥ 0 ≥ b(1)` with a summable coefficient series (so `b(1)` is finite). If there is
`R ≥ 1` with `b 1 ≤ -∑_{k ∈ N̄, k ≠ 1} |b k| * R ^ (k - 1)`, then a `[0, 1]`-valued
continuous mild solution exists, and any two such solutions (on possibly different
probability spaces) induce the same law on `C([0, ∞), C(ℝ, [0, 1]))`.

Source: Clayton Barnes, Leonid Mytnik and Zhenyao Sun, "Wright–Fisher stochastic heat
equations with irregular drifts", Probab. Theory Related Fields 194 (2026), 1711–1786,
https://doi.org/10.1007/s00440-025-01398-1. Numbering follows the arXiv version,
arXiv:2402.11160 (2024): Theorem 1.1, Theorem 1.4 and Proposition 2.2,
https://doi.org/10.48550/arXiv.2402.11160. -/
theorem weaklyWellPosed_wrightFisherSPDE
    (b : ℕ → ℝ) (binf : ℝ) (f : ℝ → ℝ)
    (hf : Continuous f)
    (hfmem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hsum : Summable b)
    (hboundary : 0 ≤ drift b binf 0 ∧ drift b binf 1 ≤ 0)
    (hradius : ∃ R : ℝ, 1 ≤ R ∧ satisfiesRadiusCondition b binf R) :
    (∃ S : WFSPDESolution, IsMildSolution b binf f S) ∧
    ∀ S₁ S₂ : WFSPDESolution,
      IsMildSolution b binf f S₁ → IsMildSolution b binf f S₂ →
      ∀ (hcont₁ : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => S₁.u p.1 p.2 ω)
        (hmem₁ : ∀ t x ω, S₁.u t x ω ∈ Set.Icc (0 : ℝ) 1)
        (hcont₂ : ∀ ω, Continuous fun p : ℝ≥0 × ℝ => S₂.u p.1 p.2 ω)
        (hmem₂ : ∀ t x ω, S₂.u t x ω ∈ Set.Icc (0 : ℝ) 1),
        @solutionLaw S₁.Ω S₁.mΩ S₁.P S₁.u hcont₁ hmem₁ =
          @solutionLaw S₂.Ω S₂.mΩ S₂.P S₂.u hcont₂ hmem₂ := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Ω, mΩ, P, F, W, u, h⟩ := ex2 hf hfmem hsum hboundary.1 hboundary.2
    exact mild_lift h
  · intro S₁ S₂ h₁ h₂ hc₁ hm₁ hc₂ hm₂
    obtain ⟨R, hR, hrad⟩ := hradius
    obtain ⟨U, CU, hU⟩ := exists_U
    let _ := S₁.mΩ
    let _ := S₂.mΩ
    have s₁ := sol_of_mild (drift_meas binf hsum) (drift_bdd binf hsum) hf hfmem
      ((mild_iff S₁).1 h₁)
    have s₂ := sol_of_mild (drift_meas binf hsum) (drift_bdd binf hsum) hf hfmem
      ((mild_iff S₂).1 h₂)
    exact law_eq s₁ s₂ (fun s G₁ G₂ hG₁ hG₂ hb₁ hb₂ h0 r L =>
      uni hU hsum hR hrad s₁ s₂ s G₁ G₂ hG₁ hG₂ hb₁ hb₂ h0 r L) hc₁ hm₁ hc₂ hm₂

end WantedExt.Biology.WrightFisherSPDEWanted

end
