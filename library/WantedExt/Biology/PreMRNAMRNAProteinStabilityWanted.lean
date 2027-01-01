/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import MathlibExt.Probability.StochasticSemigroup
public import MathlibExt.Topology.MetricSpace.LipschitzParametrizable

@[expose] public section

namespace WantedExt.Biology.PreMRNAMRNAProteinStabilityWanted

open MeasureTheory Filter
open ProbabilityTheory.StochasticSemigroup (IsDensity)
open scoped Topology BigOperators NNReal BoundedContinuousFunction

abbrev Levels := Fin 3 → ℝ
abbrev State := Levels × Bool

def stateEmbedding (z : State) : Levels × ℝ := (z.1, if z.2 then 1 else 0)

noncomputable def referenceMeasure : Measure State :=
  (volume.restrict (unitCube 3)).prod Measure.count

noncomputable abbrev DensitySpace := Lp ℝ 1 referenceMeasure

def field (a b : ℝ) (i : Bool) (x : Levels) : Levels :=
  ![(if i then 1 else 0) - x 0, a * (x 0 - x 1), b * (x 1 - x 2)]

noncomputable def convolution (c d t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s)) * Real.exp (-d * s)

noncomputable def inactiveFlow (a b t : ℝ) (x : Levels) : Levels :=
  ![Real.exp (-t) * x 0,
    Real.exp (-a * t) * x 1 + a * x 0 * convolution a 1 t,
    Real.exp (-b * t) * x 2 + b * x 1 * convolution b a t +
      a * b * x 0 * ∫ s in (0 : ℝ)..t,
        Real.exp (-b * (t - s)) * convolution a 1 s]

noncomputable def flow (a b : ℝ) (i : Bool) (t : ℝ) (x : Levels) : Levels :=
  if i then 1 + inactiveFlow a b t (x - 1) else inactiveFlow a b t x

noncomputable def survival (a b : ℝ) (q : Bool → Levels → ℝ)
    (z : State) (t : ℝ) : ℝ :=
  Real.exp (-(∫ s in (0 : ℝ)..t, q z.2 (flow a b z.2 s z.1)))

noncomputable def jumpExpectation (a b : ℝ) (q : Bool → Levels → ℝ)
    (h : State →ᵇ ℝ) : ℕ → ℝ → State → ℝ
  | 0, t, z => survival a b q z t * h (flow a b z.2 t z.1, z.2)
  | n + 1, t, z => ∫ s in (0 : ℝ)..t,
      survival a b q z s * q z.2 (flow a b z.2 s z.1) *
        jumpExpectation a b q h n (t - s) (flow a b z.2 s z.1, !z.2)

def IsDensitySemigroup (a b : ℝ) (q : Bool → Levels → ℝ)
    (P : ℝ≥0 → DensitySpace →L[ℝ] DensitySpace) : Prop :=
  P 0 = ContinuousLinearMap.id ℝ DensitySpace ∧
  (∀ s t, P (s + t) = (P s).comp (P t)) ∧
  (∀ t f, (∀ᵐ z ∂referenceMeasure, 0 ≤ f z) →
    (∀ᵐ z ∂referenceMeasure, 0 ≤ (P t f) z) ∧
      ∫ z, (P t f) z ∂referenceMeasure = ∫ z, f z ∂referenceMeasure) ∧
  (∀ f, Continuous (fun t : ℝ≥0 => P t f)) ∧
  ∀ t f, IsDensity f → ∀ h : State →ᵇ ℝ,
    ∫ z, (P t f) z * h z ∂referenceMeasure =
      ∫ z, f z * (∑' n, jumpExpectation a b q h n t z) ∂referenceMeasure

def IsTrajectory (a b : ℝ) (x : ℝ → Levels) (γ : ℝ → Bool) : Prop :=
  ContinuousOn x (Set.Ici 0) ∧ Measurable γ ∧
  (∀ t, 0 ≤ t → x t ∈ unitCube 3) ∧
  (∀ T, 0 ≤ T → ∃ J : Finset ℝ,
    ∀ t ∈ Set.Icc 0 T, t ∉ J → ContinuousAt γ t) ∧
  ∀ t, 0 ≤ t → x t = x 0 + ∫ s in (0 : ℝ)..t, field a b (γ s) (x s)

def IsInvariant (a b : ℝ) (C : Set State) : Prop :=
  ∀ x γ, IsTrajectory a b x γ → (x 0, γ 0) ∈ C →
    ∀ t, 0 ≤ t → (x t, γ t) ∈ C

def Attracts (a b : ℝ) (C : Set State) : Prop :=
  ∀ x γ, IsTrajectory a b x γ →
    Tendsto (fun t => Metric.infDist (stateEmbedding (x t, γ t))
      (stateEmbedding '' C)) atTop (𝓝 0)

noncomputable def attractor (a b : ℝ) : Set Levels :=
  closure {u | ∃ s₁ s₂ s₃ : ℝ, 0 ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ s₃ ∧
    u = inactiveFlow a b s₁ 1 - inactiveFlow a b s₂ 1 + inactiveFlow a b s₃ 1}

noncomputable def activeBoundary (a b : ℝ) : Set Levels :=
  closure {u | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
    u = flow a b true t (flow a b false s 1)}

noncomputable def inactiveBoundary (a b : ℝ) : Set Levels :=
  closure {u | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
    u = flow a b false t (flow a b true s 0)}

noncomputable def eigenAttractor (a b : ℝ) : Set Levels :=
  {u | ∃ x y z : ℝ, x ≤ 1 ∧ y ≤ x ∧ z ≤ y ∧ 0 ≤ z ∧
    u = ![x - y + z, x ^ a - y ^ a + z ^ a, x ^ b - y ^ b + z ^ b]}

noncomputable def planarAttractor (r : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧
    min (p.1 ^ r) (1 - (1 - p.1) ^ r) ≤ p.2 ∧
    p.2 ≤ max (p.1 ^ r) (1 - (1 - p.1) ^ r)}

/-- **Asymptotic stability of the pre-mRNA–mRNA–protein switching PDMP.**
For `a,b > 0`, let the inactive-to-active and active-to-inactive rates `q false`
and `q true` be continuous and strictly positive on the physical state cube.
Let `P` be its strongly continuous Markov density semigroup: `IsDensitySemigroup`
specifies positivity, mass preservation, the semigroup laws, and the exact
finite-jump expansion using the flows of `field` and survival probabilities.
Densities are nonnegative elements of real `L¹` of Lebesgue measure on the cube
times counting measure on the two gene states, with integral one.

There is a unique invariant density `f*`, every initial density converges to it
in `L¹`, and the topological support of the measure with density `f*` is
`attractor a b × {false,true}`. This compact subset of the state cube is
invariant and attracts every continuous trajectory with locally finitely many
switches satisfying the integral form of the model equations. It is contained
in every nonempty closed subset of the state cube with these two properties.
The boundary of its continuous-state part consists of the closures of the
active trajectories from the inactive trajectory of `1` and the inactive
trajectories from the active trajectory of `0`.

No distinct-eigenvalue assumption is needed for these assertions. If `1,a,b`
are pairwise distinct, in any eigenbasis ordered by the eigenvalues `-1,-a,-b` and
normalized to give `1` coordinates `(1,1,1)`, the continuous-state attractor is
`{(x-y+z,x^a-y^a+z^a,x^b-y^b+z^b) | 1 ≥ x ≥ y ≥ z ≥ 0}`.
Its projection onto coordinates with decay rates `c,d` is the planar region
between `v=u^(d/c)` and `v=1-(1-u)^(d/c)`, for `0 ≤ u ≤ 1`.
Continuity of the rates is the source's standing model hypothesis; minimality
is among nonempty closed sets, and support means measure support, not the
pointwise support of a representative of an `L¹` class.

Source: R. Rudnicki and A. Tomski, "On a stochastic gene expression with
pre-mRNA, mRNA and protein contribution", arXiv:1505.06147 (2015),
https://doi.org/10.48550/arXiv.1505.06147, Section 2.4, Theorem 1,
Appendices A and B (including Remark 3). -/
public theorem_wanted asymptotic_stability
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (q : Bool → Levels → ℝ)
    (hq_cont : ∀ i, ContinuousOn (q i) (unitCube 3))
    (hq_pos : ∀ i x, x ∈ unitCube 3 → 0 < q i x)
    (P : ℝ≥0 → DensitySpace →L[ℝ] DensitySpace)
    (hP : IsDensitySemigroup a b q P) :
    (∃ fstar : DensitySpace, IsDensity fstar ∧
      (∀ t, P t fstar = fstar) ∧
      (∀ g : DensitySpace, IsDensity g → (∀ t, P t g = g) → g = fstar) ∧
      (∀ f : DensitySpace, IsDensity f →
        Tendsto (fun t => ‖P t f - fstar‖) atTop (𝓝 0)) ∧
      (referenceMeasure.withDensity (fun z => ENNReal.ofReal (fstar z))).support =
        (attractor a b).prod Set.univ) ∧
    IsCompact (attractor a b) ∧ (attractor a b).Nonempty ∧
    attractor a b ⊆ unitCube 3 ∧
    frontier (attractor a b) = activeBoundary a b ∪ inactiveBoundary a b ∧
    IsInvariant a b ((attractor a b).prod Set.univ) ∧
    Attracts a b ((attractor a b).prod Set.univ) ∧
    (∀ C : Set State, C.Nonempty → IsClosed C → C ⊆ (unitCube 3).prod Set.univ →
      IsInvariant a b C → Attracts a b C → (attractor a b).prod Set.univ ⊆ C) ∧
    (a ≠ b → a ≠ 1 → b ≠ 1 →
      ∀ E : Levels ≃L[ℝ] Levels, E 1 = 1 →
        (∀ u, field a b false (E u) = E ![-u 0, -a * u 1, -b * u 2]) →
        E.symm '' attractor a b = eigenAttractor a b ∧
          ∀ i j : Fin 3, i ≠ j →
            (fun u : Levels => (u i, u j)) '' (E.symm '' attractor a b) =
              planarAttractor (![1, a, b] j / ![1, a, b] i))

end WantedExt.Biology.PreMRNAMRNAProteinStabilityWanted
