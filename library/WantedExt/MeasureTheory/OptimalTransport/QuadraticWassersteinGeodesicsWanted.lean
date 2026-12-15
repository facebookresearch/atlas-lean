/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import MathlibExt.Topology.MetricSpace.GeodesicSpace

/-!
# Quadratic Wasserstein spaces and dynamical optimal plans

This file packages the finite-second-moment probability measures on a Polish metric space and
states completeness, separability and geodesic-superposition results for the quadratic Wasserstein
distance.

The transport cost, Wasserstein distance, couplings, finiteness and metric laws are those of
`MathlibExt.MeasureTheory.OptimalTransport.Wasserstein`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace MathlibExt.MeasureTheory.OptimalTransport.QuadraticWassersteinWanted

/-- **Metric measure space.** A complete separable metric space with its Borel σ-algebra, equipped
with a nonzero measure that is finite on bounded sets.

Source: [K.-T. Sturm, *On the geometry of metric measure spaces. I* (§3.1, p.
83)][sturm2006geometry1], for a complete separable metric space with a Borel measure, there only
locally finite (finite on all sufficiently small balls); finiteness on bounded sets and
`measure ≠ 0` are introduced here, following the page. -/
structure MetricMeasureSpace (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X] where
  /-- The reference measure. -/
  measure : Measure X
  /-- The reference measure is not zero. -/
  measure_ne_zero : measure ≠ 0
  /-- Every bounded set has finite measure. -/
  measure_lt_top_of_isBounded : ∀ s : Set X, Bornology.IsBounded s → measure s < ∞

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- A probability measure has finite second moment if its squared distance from some base point has
finite integral.

Source: [K.-T. Sturm, *On the geometry of metric measure spaces. I* (§2.3, p.
76)][sturm2006geometry1]. -/
def HasFiniteSecondMoment (μ : ProbabilityMeasure X) : Prop :=
  ∃ x₀ : X, ∫⁻ x, edist x₀ x ^ (2 : ℝ) ∂(μ : Measure X) < ∞

/-- The quadratic Wasserstein space `P₂(X)` consists of the probability measures on `X` with finite
second moment.

Source: [K.-T. Sturm, *On the geometry of metric measure spaces. I* (§2.3, p.
76)][sturm2006geometry1]. -/
abbrev QuadraticWassersteinSpace := {μ : ProbabilityMeasure X // HasFiniteSecondMoment μ}

/-- The quadratic Wasserstein distance on `P₂(X)`: the distance `wasserstein 2` between the
underlying probability measures.

Source: [K.-T. Sturm, *On the geometry of metric measure spaces. I* (§2.3, equation (2.6), p.
76)][sturm2006geometry1]. -/
noncomputable def quadraticWassersteinEDist
    (μ ν : QuadraticWassersteinSpace (X := X)) : ℝ≥0∞ :=
  wasserstein 2 μ.1 ν.1

/-- **Finite second moments are independent of the base point.** A probability measure has finite
second moment about some point if and only if it has finite second moment about every point.

Source: [K.-T. Sturm, *On the geometry of metric measure spaces. I* (§2.3, p.
76)][sturm2006geometry1]. -/
theorem_wanted hasFiniteSecondMoment_iff_forall (μ : ProbabilityMeasure X) :
    HasFiniteSecondMoment μ ↔
      ∀ x₀ : X, ∫⁻ x, edist x₀ x ^ (2 : ℝ) ∂(μ : Measure X) < ∞

/-- **The quadratic Wasserstein space is complete and separable.** If `X` is a nonempty Polish
metric space with its Borel σ-algebra, every `W₂`-Cauchy sequence in `P₂(X)` converges in `W₂`,
and `P₂(X)` has a countable `W₂`-dense family.

Source: [K.-T. Sturm, *On the geometry of metric measure spaces. I* (Proposition 2.10(i), p.
76)][sturm2006geometry1]. -/
theorem_wanted quadraticWassersteinSpace_complete_separable [BorelSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [Nonempty X] :
    (∀ μ : ℕ → QuadraticWassersteinSpace (X := X),
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n →
        quadraticWassersteinEDist (μ m) (μ n) < ε) →
      ∃ ν : QuadraticWassersteinSpace (X := X),
        ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ n, N ≤ n →
          quadraticWassersteinEDist (μ n) ν < ε) ∧
    ∃ dense : ℕ → QuadraticWassersteinSpace (X := X),
      ∀ μ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ n, quadraticWassersteinEDist μ (dense n) < ε

/-- Continuous paths on the unit interval that are constant-speed minimizing geodesics.

Source: [S. Lisini, *Characterization of absolutely continuous curves in Wasserstein spaces*
(author's version, Section 4, equation (58))][lisini2008curves-author]. -/
structure GeodesicPath (X : Type*) [MetricSpace X] where
  /-- The underlying continuous path. -/
  toContinuousMap : C(Set.Icc (0 : ℝ) 1, X)
  /-- Distances along the path scale linearly with the time difference. -/
  dist_apply : ∀ s t,
    dist (toContinuousMap s) (toContinuousMap t) =
      |(s : ℝ) - (t : ℝ)| *
        dist (toContinuousMap ⟨0, by norm_num⟩) (toContinuousMap ⟨1, by norm_num⟩)

instance : CoeFun (GeodesicPath X) (fun _ => Set.Icc (0 : ℝ) 1 → X) :=
  ⟨fun γ => γ.toContinuousMap⟩

noncomputable instance : MeasurableSpace (GeodesicPath X) :=
  MeasurableSpace.comap GeodesicPath.toContinuousMap (borel _)

/- Evaluation at a fixed time is measurable for the Borel structure inherited from the uniform
metric on continuous paths. -/
theorem measurable_geodesicPath_eval [BorelSpace X] (t : Set.Icc (0 : ℝ) 1) :
    Measurable (fun γ : GeodesicPath X => γ t) := by
  let _ : MeasurableSpace C(Set.Icc (0 : ℝ) 1, X) := borel _
  let _ : BorelSpace C(Set.Icc (0 : ℝ) 1, X) := ⟨rfl⟩
  have h : Continuous (fun γ : C(Set.Icc (0 : ℝ) 1, X) => γ t) :=
    continuous_eval_const t
  exact h.measurable.comp (comap_measurable _)

/- Taking the two endpoints of a geodesic path is measurable. -/
theorem measurable_geodesicPath_endpoints [BorelSpace X] :
    Measurable (fun γ : GeodesicPath X =>
      (γ ⟨0, by norm_num⟩, γ ⟨1, by norm_num⟩)) :=
  (measurable_geodesicPath_eval ⟨0, by norm_num⟩).prodMk
    (measurable_geodesicPath_eval ⟨1, by norm_num⟩)

/-- The law at time `t` of a probability measure on constant-speed minimizing geodesics, when `X`
has its Borel σ-algebra. For another σ-algebra the evaluation map need not be almost everywhere
measurable, and `ProbabilityMeasure.map` then returns a default Dirac measure instead of the law.

Source: [S. Lisini, *Characterization of absolutely continuous curves in Wasserstein spaces*
(author's version, Theorem 4.2, condition (ii))][lisini2008curves-author]. -/
noncomputable def evalPushforward (π : ProbabilityMeasure (GeodesicPath X))
    (t : Set.Icc (0 : ℝ) 1) : ProbabilityMeasure X :=
  π.map (fun γ => γ t)

/-- The joint law of the two endpoints of a probability measure on geodesics, when `X` has its Borel
σ-algebra. As for `evalPushforward`, `ProbabilityMeasure.map` returns a default Dirac measure when
the endpoint map is not almost everywhere measurable.

Source: [S. Lisini, *Characterization of absolutely continuous curves in Wasserstein spaces*
(author's version, Theorem 4.2, condition (iii))][lisini2008curves-author]. -/
noncomputable def endpointPushforward
    (π : ProbabilityMeasure (GeodesicPath X)) : ProbabilityMeasure (X × X) :=
  π.map fun γ => (γ ⟨0, by norm_num⟩, γ ⟨1, by norm_num⟩)

/-- A coupling is quadratic-optimal if its quadratic cost attains `transportCost 2`.

Source: [K.-T. Sturm, *On the geometry of metric measure spaces. I* (§2.3, equation (2.6), p.
76)][sturm2006geometry1]. -/
def IsQuadraticOptimalCoupling (μ ν : ProbabilityMeasure X)
    (κ : ProbabilityMeasure (X × X)) : Prop :=
  IsCoupling μ ν κ ∧
    ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(κ : Measure (X × X)) = transportCost 2 μ ν

/-- A probability measure on constant-speed minimizing geodesics is an optimal dynamical plan if
its endpoint pushforward is an optimal quadratic coupling.

Source: [S. Lisini, *Characterization of absolutely continuous curves in Wasserstein spaces*
(author's version, Theorem 4.2, conditions (i) and (iii))][lisini2008curves-author]. -/
def IsOptimalDynamicalPlan (μ ν : QuadraticWassersteinSpace (X := X))
    (π : ProbabilityMeasure (GeodesicPath X)) : Prop :=
  IsQuadraticOptimalCoupling μ.1 ν.1 (endpointPushforward π)

/-- A path in `P₂(X)` is a constant-speed `W₂`-geodesic when Wasserstein distances along it scale
linearly with the difference of the parameters.

Source: [S. Lisini, *Characterization of absolutely continuous curves in Wasserstein spaces*
(author's version, Section 4 and Theorem 4.2)][lisini2008curves-author]. -/
def IsConstantSpeedWassersteinGeodesic
    (μ : Set.Icc (0 : ℝ) 1 → QuadraticWassersteinSpace (X := X)) : Prop :=
  ∀ s t, quadraticWassersteinEDist (μ s) (μ t) =
    ENNReal.ofReal |(s : ℝ) - (t : ℝ)| *
      quadraticWassersteinEDist (μ ⟨0, by norm_num⟩) (μ ⟨1, by norm_num⟩)

/-- **Every constant-speed Wasserstein geodesic has an optimal dynamical plan.** On a Polish
geodesic space with its Borel σ-algebra, every constant-speed `W₂`-geodesic `μ_t` in `P₂(X)` is
the family of time marginals of a probability measure on constant-speed minimizing geodesics whose
endpoint pushforward is an optimal quadratic coupling.

Source: [S. Lisini, *Characterization of absolutely continuous curves in Wasserstein spaces*
(author's version, Theorem 4.2)][lisini2008curves-author]. -/
theorem_wanted exists_optimalDynamicalPlan_of_isConstantSpeedWassersteinGeodesic
    [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] (hX : Metric.IsGeodesicSpace X)
    (μ : Set.Icc (0 : ℝ) 1 → QuadraticWassersteinSpace (X := X))
    (hμ : IsConstantSpeedWassersteinGeodesic μ) :
    ∃ π : ProbabilityMeasure (GeodesicPath X),
      IsOptimalDynamicalPlan (μ ⟨0, by norm_num⟩) (μ ⟨1, by norm_num⟩) π ∧
        ∀ t, evalPushforward π t = (μ t).1

end MathlibExt.MeasureTheory.OptimalTransport.QuadraticWassersteinWanted
