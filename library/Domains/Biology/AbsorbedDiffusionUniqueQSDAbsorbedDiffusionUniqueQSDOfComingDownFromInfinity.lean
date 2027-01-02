/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Uniqueness of the quasi-stationary distribution of an absorbed diffusion

The diffusion `dZⁱ = bᵢ(Z) dt + √(aᵢ(Zⁱ)) dWⁱ` on the closed orthant, absorbed on its faces, is
given by its martingale problem. Under the hypotheses H1--H4 of Hening, Qi, Shen and Yi it comes
down from infinity, it has exactly one quasi-stationary distribution, and the law conditioned on
survival converges to it exponentially from every initial law at a rate that is sharp for a
bounded continuous observable and almost every starting point.

The first two namespaces hold the definitions of the statement. The proof is self-contained:

* the coordinates `x = ∫ a⁻¹ᐟ²` turn the generator into `½ Δ + c · ∇`; Dynkin's formula in boxes and
  Duhamel's formula with products of sines give uniqueness of the killed kernels, the semigroup
  property, local equicontinuity and irreducibility;
* Lyapunov functions give uniform tightness, so the semigroup is compact on bounded functions, and
  a Perron argument gives the quasi-stationary distribution and a spectral gap;
* a trace argument for discretised resolvents gives a second eigenvalue;
* a Carleman inequality shows that a second eigenfunction vanishes on a null set only, which gives
  sharpness for almost every starting point.
-/

@[expose] public section

namespace WantedExt.Biology.AbsorbedDiffusionQuasiStationaryWanted

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal BigOperators BoundedContinuousFunction

noncomputable section

/-- The open positive orthant. -/
def orthant (d : ℕ) : Set (Fin d → ℝ) := {z | ∀ i, 0 < z i}

/-- The closed positive orthant. -/
def closedOrthant (d : ℕ) : Set (Fin d → ℝ) := {z | ∀ i, 0 ≤ z i}

/-- Extinction occurs when at least one coordinate vanishes. -/
def extinction (d : ℕ) : Set (Fin d → ℝ) :=
  {z | z ∈ closedOrthant d ∧ ∃ i, z i = 0}

/-- Continuous paths, including their absorbed part. -/
abbrev Path (d : ℕ) := C(ℝ≥0, Fin d → ℝ)

/-- Lebesgue measure on the open orthant, transported through its subtype inclusion. -/
noncomputable def orthantVolume (d : ℕ) : Measure (orthant d) :=
  Measure.comap Subtype.val (volume : Measure (Fin d → ℝ))

/-- Coordinate derivatives on the closed orthant; at its boundary these are one-sided. -/
noncomputable def coordinateDerivative (d : ℕ) (f : (Fin d → ℝ) → ℝ) (i : Fin d)
    (z : Fin d → ℝ) : ℝ :=
  lineDerivWithin ℝ f (closedOrthant d) z (Pi.single i 1)

/-- The drift applied to a scalar function. -/
noncomputable def driftDerivative (d : ℕ) (b : (Fin d → ℝ) → Fin d → ℝ)
    (V : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) : ℝ :=
  ∑ i, b z i * coordinateDerivative d V i z

/-- Spatial infinity within a set $s$: the filter of $\|z\|\to\infty$ with $z\in s$,
for the sup norm on `Fin d → ℝ`. The source uses the Euclidean norm, which gives
the same filter; that is not proved here. -/
def spatialInfinity (d : ℕ) (s : Set (Fin d → ℝ)) : Filter (Fin d → ℝ) :=
  Filter.comap (fun z => ‖z‖) atTop ⊓ Filter.principal s

/-- Hypothesis (H1) on the diffusion coefficients: for every $i$, $a_i$ is $C^2$
on $[0,\infty)$ (one-sided derivatives at $0$), $a_i(0)=0$, $a_i'(0)>0$,
$a_i>0$ on $(0,\infty)$, $|a_i'(s)|^2/a_i(s)+a_i''(s)$ is bounded above
for all large $s$ (a finite upper limit as $s\to\infty$), and
$\int_1^\infty a_i(s)^{-1/2}\,ds=\infty$. -/
def DiffusionHypotheses (d : ℕ) (a : Fin d → ℝ → ℝ) : Prop :=
  ∀ i, ContDiffOn ℝ 2 (a i) (Ici 0) ∧ a i 0 = 0 ∧
    0 < derivWithin (a i) (Ici 0) 0 ∧
    (∀ s, 0 < s → 0 < a i s) ∧
    (∃ M : ℝ, ∀ᶠ s in atTop,
      |derivWithin (a i) (Ici 0) s| ^ 2 / a i s +
        derivWithin (derivWithin (a i) (Ici 0)) (Ici 0) s ≤ M) ∧
    (∫⁻ s in Ici (1 : ℝ), ENNReal.ofReal ((Real.sqrt (a i s))⁻¹)) = ⊤

/-- H2: continuously differentiable drift on the closed orthant, vanishing on
each corresponding extinction face. -/
def DriftHypotheses (d : ℕ) (b : (Fin d → ℝ) → Fin d → ℝ) : Prop :=
  (∀ i, ContDiffOn ℝ 1 (fun z => b z i) (closedOrthant d)) ∧
  (∀ z ∈ closedOrthant d, ∀ i, z i = 0 → b z i = 0)

/-- Hypothesis (H3): $V$ is positive and $C^2$ on the closed orthant, and
(1) $V(z)\to\infty$ and $(b\cdot\nabla V)(z)\to-\infty$ as $\|z\|\to\infty$
in the closed orthant; (2) there is a continuous $\tilde V:[0,\infty)\to[0,\infty)$
with $\int_1^\infty e^{-\beta\tilde V(s)}/a_i(s)\,ds<\infty$ for every $\beta>0$
and every $i$, and $V(z)\ge\sum_i\tilde V(z_i)$ on the open orthant;
(3) $\big(\sum_i(|\partial_i b_i|+|a_i'b_i|/a_i+|a_i'\partial_i V|
+|a_i\partial^2_{ii}V|)\big)/(b\cdot\nabla V)\to0$ as $\|z\|\to\infty$
in the open orthant; (4) there are $C,R>0$ with
$\sum_i(a_i|\partial_i V|^2+b_i^2/a_i)\le-C\,b\cdot\nabla V$ at every point
of the open orthant with some coordinate at least $R$. Here $a_i$ and $a_i'$
are evaluated at $z_i$, $a_i'$ is the one-sided derivative on $[0,\infty)$,
and $\partial_i$ are coordinate derivatives within the closed orthant. -/
def LyapunovHypotheses (d : ℕ) (a : Fin d → ℝ → ℝ)
    (b : (Fin d → ℝ) → Fin d → ℝ) (V : (Fin d → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ 2 V (closedOrthant d) ∧
  (∀ z ∈ closedOrthant d, 0 < V z) ∧
  Tendsto V (spatialInfinity d (closedOrthant d)) atTop ∧
  Tendsto (driftDerivative d b V) (spatialInfinity d (closedOrthant d)) atBot ∧
  (∃ Vtilde : ℝ → ℝ, ContinuousOn Vtilde (Ici 0) ∧
    (∀ s, 0 ≤ s → 0 ≤ Vtilde s) ∧
    (∀ β : ℝ, 0 < β → ∀ i, IntegrableOn
      (fun s => Real.exp (-β * Vtilde s) / a i s) (Ici 1)) ∧
    (∀ z ∈ orthant d, (∑ i, Vtilde (z i)) ≤ V z)) ∧
  Tendsto (fun z =>
    (∑ i, (|coordinateDerivative d (fun y => b y i) i z| +
      |derivWithin (a i) (Ici 0) (z i) * b z i| / a i (z i) +
      |derivWithin (a i) (Ici 0) (z i) * coordinateDerivative d V i z| +
      |a i (z i) * coordinateDerivative d (coordinateDerivative d V i) i z|)) /
      driftDerivative d b V z) (spatialInfinity d (orthant d)) (𝓝 0) ∧
  (∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ z ∈ orthant d,
    (¬ ∀ i, z i < R) →
    (∑ i, (a i (z i) * |coordinateDerivative d V i z| ^ 2 + b z i ^ 2 / a i (z i))) ≤
      -C * driftDerivative d b V z)

/-- The generator of $dZ^i=b_i(Z)\,dt+\sqrt{a_i(Z^i)}\,dW^i$ applied to $f$,
killed off the open orthant: at a point $z$ of the open orthant its value is
$\sum_i\big(b_i(z)\,\partial_i f(z)+\tfrac12 a_i(z_i)\,\partial_i\partial_i f(z)\big)$,
with coordinate derivatives within the closed orthant, and it is $0$ at every other point. -/
noncomputable def absorbedGenerator (d : ℕ) (a : Fin d → ℝ → ℝ)
    (b : (Fin d → ℝ) → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (z : Fin d → ℝ) : ℝ :=
  (orthant d).indicator (fun y => ∑ i,
    (b y i * coordinateDerivative d f i y +
      a i (y i) * coordinateDerivative d (coordinateDerivative d f i) i y / 2)) z

/-- $P$ is the law of the diffusion $dZ^i=b_i(Z)\,dt+\sqrt{a_i(Z^i)}\,dW^i$
(independent Brownian motions) started at $x$ and absorbed at extinction, given by
its martingale problem on continuous paths: $P$ is a probability measure; almost surely
the path starts at $x$, stays in the closed orthant, and stays where it is once it is
in the extinction set; and for some filtration to which the coordinate process is adapted,
$f(\omega_t)-f(\omega_0)-\int_0^t$ `absorbedGenerator` $f(\omega_s)\,ds$ is a martingale
for every compactly supported $C^2$ function $f$ on $\mathbb R^d$.
Paths are defined for all times, so the process does not explode. -/
def IsAbsorbedDiffusionLaw (d : ℕ) (a : Fin d → ℝ → ℝ)
    (b : (Fin d → ℝ) → Fin d → ℝ) (x : orthant d) (P : Measure (Path d)) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ᵐ ω ∂P, ω 0 = x.val ∧ (∀ t, ω t ∈ closedOrthant d) ∧
    ∀ s t, s ≤ t → ω s ∈ extinction d → ω t = ω s) ∧
  ∃ F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Path d)),
    Adapted F (fun t ω => ω t) ∧
    ∀ f : (Fin d → ℝ) → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      Martingale (fun (t : ℝ≥0) ω => f (ω t) - f (ω 0) -
        ∫ s in (0 : ℝ)..(t : ℝ), absorbedGenerator d a b f (ω s.toNNReal)) F P

/-- First positive extinction time, with infinity when the hitting set is empty. -/
noncomputable def extinctionTime (d : ℕ) (ω : Path d) : ℝ≥0∞ :=
  sInf {t | ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ≥0∞) = t ∧ ω s ∈ extinction d}

open Classical in
/-- Extend evaluation into the interior by an arbitrary interior point off survival.
The extension is used only under the measure restricted to surviving paths. -/
noncomputable def interiorEvaluation (d : ℕ) (t : ℝ≥0) (ω : Path d) : orthant d :=
  if h : ω t ∈ orthant d then ⟨ω t, h⟩
  else ⟨fun _ => 1, fun _ => zero_lt_one⟩

/-- The subprobability law at time `t` before extinction, mixed over an initial law. -/
noncomputable def killedLaw (d : ℕ) (P : orthant d → Measure (Path d))
    (μ : Measure (orthant d)) (t : ℝ≥0) : Measure (orthant d) :=
  Measure.map (interiorEvaluation d t)
    ((μ.bind P).restrict {ω | ω t ∈ orthant d})

/-- The conditional expectation given survival; the denominator is the survival probability. -/
noncomputable def survivalExpectation (d : ℕ) (P : orthant d → Measure (Path d))
    (μ : Measure (orthant d)) (f : orthant d →ᵇ ℝ) (t : ℝ≥0) : ℝ :=
  (∫ y, f y ∂killedLaw d P μ t) / (killedLaw d P μ t univ).toReal

/-- A QSD is a probability law invariant under conditioning on survival, with
strictly positive survival probability at every finite time. -/
def IsQSD (d : ℕ) (P : orthant d → Measure (Path d))
    (μ : Measure (orthant d)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ t : ℝ≥0, 0 < killedLaw d P μ t univ ∧
    killedLaw d P μ t = (killedLaw d P μ t univ) • μ

/-- Compact support inside the open orthant. -/
def HasCompactlySupportedLaw (d : ℕ) (μ : Measure (orthant d)) : Prop :=
  ∃ K : Set (orthant d), IsCompact K ∧ μ Kᶜ = 0

/-- The least proportion of an arbitrary positive-time unit interval lying in `K`. -/
noncomputable def unitIntervalDensity (K : Set ℝ) : ℝ :=
  ⨅ T : {T : ℝ // 0 < T}, (volume (K ∩ Ioo T.val (T.val + 1))).toReal

end

end WantedExt.Biology.AbsorbedDiffusionQuasiStationaryWanted

namespace WantedExt.Biology.AbsorbedDiffusionUniqueQSDWanted

open MeasureTheory Filter Set Topology
open WantedExt.Biology.AbsorbedDiffusionQuasiStationaryWanted
open scoped ENNReal NNReal BigOperators BoundedContinuousFunction

noncomputable section

/-- The open positive box $B_R^+=(0,R)^d$. -/
def positiveBox (d : ℕ) (R : ℝ) : Set (Fin d → ℝ) :=
  {z | ∀ i, 0 < z i ∧ z i < R}

/-- H4: for some $C,\gamma,R_*>0$, the weighted diffusion energy tends to zero
at spatial infinity in the open orthant and the generator of $V$ is at most
$-C V^{\gamma+1}$ outside $B_{R_*}^+$. Powers have real exponents; derivatives
are taken within the closed orthant, as in H1--H3. -/
def ComingDownFromInfinityHypotheses (d : ℕ) (a : Fin d → ℝ → ℝ)
    (b : (Fin d → ℝ) → Fin d → ℝ) (V : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ C γ Rstar : ℝ, 0 < C ∧ 0 < γ ∧ 0 < Rstar ∧
    Tendsto (fun z => V z ^ (-γ - 2) *
      ∑ i, a i (z i) * |coordinateDerivative d V i z| ^ 2)
      (spatialInfinity d (orthant d)) (𝓝 0) ∧
    ∀ z ∈ orthant d, z ∉ positiveBox d Rstar →
      (∑ i, a i (z i) * coordinateDerivative d (coordinateDerivative d V i) i z) / 2 +
        driftDerivative d b V z ≤ -C * V z ^ (γ + 1)

/-- Exit from $\mathcal U\setminus B_R^+$, including either box entry or absorption.
The value is infinity if the path never exits. -/
def boxExitTime (d : ℕ) (R : ℝ) (ω : Path d) : ℝ≥0∞ :=
  hittingAfter (fun (t : ℝ≥0) (ω : Path d) => ω t)
    (orthant d \ positiveBox d R)ᶜ 0 ω

/-- The extended expectation of $e^{\lambda T_R}$ under the law started at `x`.
An infinite exit time contributes infinity. -/
def exponentialExitMoment (d : ℕ) (P : orthant d → Measure (Path d))
    (lambda R : ℝ) (x : orthant d) : ℝ≥0∞ :=
  ∫⁻ ω, if boxExitTime d R ω = ⊤ then ⊤
    else ENNReal.ofReal (Real.exp (lambda * (boxExitTime d R ω).toReal)) ∂P x

end

end WantedExt.Biology.AbsorbedDiffusionUniqueQSDWanted

end

namespace Domains.Biology.AbsorbedDiffusionUniqueQSD

open MeasureTheory Filter Set Topology
open WantedExt.Biology.AbsorbedDiffusionQuasiStationaryWanted
open WantedExt.Biology.AbsorbedDiffusionUniqueQSDWanted
open scoped ENNReal NNReal BigOperators BoundedContinuousFunction ContDiff

noncomputable section

section

/-- Euclidean space with the sup norm. -/
private abbrev E (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

/-- The open box with corners `α` and `β`. -/
private def box (α β : E d) : Set (E d) := Set.pi univ fun i => Ioo (α i) (β i)

/-- Partial derivative. -/
private def pd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin d) (f : E d → F)
    (x : E d) : F := fderiv ℝ f x (Pi.single i 1)

/-- The generator `½ Δ + c · ∇`. -/
private def LL (c : E d → E d) (f : E d → ℝ) (x : E d) : ℝ :=
  ∑ i, (pd i (pd i f) x / 2 + c x i * pd i f x)

/-- Lower corner of the `n`-th box of the exhaustion of the orthant. -/
private def lo (d n : ℕ) : E d := fun _ => (1 / 2 : ℝ) ^ n

/-- Upper corner of the `n`-th box of the exhaustion of the orthant. -/
private def hi (d n : ℕ) : E d := fun _ => (2 : ℝ) ^ n

/-- Kernels `p t x` of the diffusion killed on leaving the orthant and `q α β t x` of the
diffusion killed on leaving the box, with generator `LL c`. Times below zero mean time zero. -/
private structure KD (d : ℕ) (c : E d → E d) (p : ℝ → E d → Measure (E d))
    (q : E d → E d → ℝ → E d → Measure (E d)) : Prop where
  c_smooth : ContDiffOn ℝ 1 c (orthant d)
  p_meas : Measurable fun z : ℝ × E d => p z.1 z.2
  p_le : ∀ t x, p t x univ ≤ 1
  p_supp : ∀ t x, p t x (orthant d)ᶜ = 0
  p_zero : ∀ x ∈ orthant d, p 0 x = Measure.dirac x
  q_meas : ∀ α β, Measurable fun z : ℝ × E d => q α β z.1 z.2
  q_supp : ∀ α β t x, q α β t x (box α β)ᶜ = 0
  q_out : ∀ α β t x, x ∉ box α β → q α β t x = 0
  q_le : ∀ α β, (∀ i, 0 < α i) → ∀ t x, q α β t x ≤ p t x
  q_mono : ∀ α β α' β', (∀ i, 0 < α' i) → box α β ⊆ box α' β' →
    ∀ t x, q α β t x ≤ q α' β' t x
  q_zero : ∀ α β, (∀ i, 0 < α i) → ∀ x ∈ box α β, q α β 0 x = Measure.dirac x
  q_exh : ∀ t x, x ∈ orthant d → ∀ A, MeasurableSet A →
    Tendsto (fun n : ℕ => q (lo d n) (hi d n) t x A) atTop (𝓝 (p t x A))
  q_fwd : ∀ α β, (∀ i, 0 < α i) → ∀ x ∈ box α β, ∀ f : E d → ℝ,
    ContDiffOn ℝ 2 f (orthant d) → (∀ y ∈ frontier (box α β), 0 ≤ f y) →
    ∀ s t, 0 ≤ s → s ≤ t →
      ∫ y, f y ∂q α β t x ≤
        (∫ y, f y ∂q α β s x) + ∫ r in s..t, ∫ y, LL c f y ∂q α β r x

/-- Products of sines vanishing on the faces of the box. -/
private def sn (α β : E d) (k : Fin d → ℕ) (x : E d) : ℝ :=
  ∏ i, Real.sin (Real.pi * k i * (x i - α i) / (β i - α i))

/-- Finite linear combinations of the sine products. -/
private def SS (α β : E d) : Submodule ℝ (E d → ℝ) := Submodule.span ℝ (Set.range (sn α β))

/-- `sn α β k` is an eigenfunction of `½ Δ` with eigenvalue `- lam α β k`. -/
private def lam (α β : E d) (k : Fin d → ℕ) : ℝ := ∑ i, (Real.pi * k i / (β i - α i)) ^ 2 / 2

/-- The standard Gaussian measure. -/
private def gau (d : ℕ) : Measure (E d) := Measure.pi fun _ => ProbabilityTheory.gaussianReal 0 1

/-- The heat operator of `½ Δ` on the whole space. -/
private def heat (t : ℝ) (f : E d → ℝ) (x : E d) : ℝ := ∫ y, f (x + √t • y) ∂gau d

/-- Time averaged tightness, uniform in the starting point. -/
private def TightAvg (p : ℝ → E d → Measure (E d)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a b : E d, (∀ i, 0 < a i) ∧ ∀ x ∈ orthant d,
    ∫⁻ s in Icc (0 : ℝ) 1, p s x (Icc a b)ᶜ ≤ ENNReal.ofReal ε

/-- The zero order term after conjugation with `exp Θ` and integration by parts. -/
private def Wth (c : E d → E d) (Θ : E d → ℝ) (x : E d) : ℝ :=
  ∑ i, (pd i (fun y => c y i) x / 2 - (pd i Θ x) ^ 2 / 2 - c x i * pd i Θ x)

/-- Coercivity with weight `Θ`. -/
private def Coer (c : E d → E d) (Θ : E d → ℝ) (c0 C0 : ℝ) : Prop :=
  ContDiffOn ℝ 2 Θ (orthant d) ∧ 0 < c0 ∧ ∀ x ∈ orthant d, c0 * ‖x‖ - C0 ≤ Wth c Θ x

/-- The resolvent of a family of kernels. -/
private def Rq {S F : Type*} [MeasurableSpace S] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : ℝ → S → Measure S) (l : ℝ) (g : S → F) (x : S) : F :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-l * t) • ∫ y, g y ∂q t x

/-- A sub-Markov semigroup of kernels that is strong Feller, irreducible and uniformly tight. -/
private structure SG {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (P : ℝ → S → Measure S) : Prop where
  meas : Measurable fun z : ℝ × S => P z.1 z.2
  mass : ∀ t x, P t x univ ≤ 1
  zero : ∀ x, P 0 x = Measure.dirac x
  semi : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ x A, MeasurableSet A →
    P (s + t) x A = ∫⁻ y, P t y A ∂P s x
  equi : ∀ T : ℝ, 0 < T → ∀ x₀ : S, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝 x₀, ∀ t, T ≤ t →
    ∀ h : S → ℝ, Measurable h → (∀ y, |h y| ≤ 1) →
      |(∫ y, h y ∂P t x) - ∫ y, h y ∂P t x₀| ≤ ε
  time : ∀ x : S, ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε → ∀ᶠ t' in 𝓝 t,
    ∀ h : S → ℝ, Measurable h → (∀ y, |h y| ≤ 1) →
      |(∫ y, h y ∂P t' x) - ∫ y, h y ∂P t x| ≤ ε
  irred : ∀ t : ℝ, 0 < t → ∀ x : S, ∀ U : Set S, IsOpen U → U.Nonempty → 0 < P t x U
  tight : ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε → ∃ K : Set S, IsCompact K ∧
    ∀ x, P t x Kᶜ ≤ ENNReal.ofReal ε

/-- Perron data: a positive bounded eigenfunction and an eigenprobability. -/
private structure Perron {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (P : ℝ → S → Measure S) (r : ℝ) (φ : S →ᵇ ℝ) (μ : Measure S) : Prop where
  r_pos : 0 < r
  φ_pos : ∀ x, 0 < φ x
  prob : IsProbabilityMeasure μ
  right : ∀ t : ℝ, 0 ≤ t → ∀ x, ∫ y, φ y ∂P t x = r ^ t * φ x
  left : ∀ t : ℝ, 0 ≤ t → ∀ A, MeasurableSet A →
    ∫⁻ x, P t x A ∂μ = ENNReal.ofReal (r ^ t) * μ A

/-- Second eigenfunction: exact exponential decay with a phase, on the kernel of `μ`. -/
private def Second {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (P : ℝ → S → Measure S) (μ : Measure S) (ρ w : ℝ) (g : S →ᵇ ℂ) : Prop :=
  g ≠ 0 ∧ ∫ y, g y ∂μ = 0 ∧ ∀ t : ℝ, 0 ≤ t → ∀ x,
    ∫ y, g y ∂P t x = (ρ ^ t : ℝ) * Complex.exp (w * t * Complex.I) * g x

/-- Exponential approach to the Perron projection at every rate above `ρ`. -/
private def Gap {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (P : ℝ → S → Measure S) (r : ℝ) (φ : S →ᵇ ℝ) (μ : Measure S) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ρ < r ∧ ∀ ρ' : ℝ, ρ < ρ' → ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ f : S →ᵇ ℂ, ∀ x,
    ‖(∫ y, f y ∂P t x) - ((r ^ t * φ x / ∫ y, φ y ∂μ : ℝ) : ℂ) * ∫ y, f y ∂μ‖ ≤
      C * ρ' ^ t * ‖f‖

/-- Restriction of the kernels to the orthant as a type. -/
private def pX (p : ℝ → E d → Measure (E d)) (t : ℝ) (x : orthant d) : Measure (orthant d) :=
  (p t x.1).comap Subtype.val

open Classical in
/-- Extension by zero of a function on the orthant. -/
private def ext {F : Type*} [Zero F] (g : orthant d → F) (x : E d) : F :=
  if h : x ∈ orthant d then g ⟨x, h⟩ else 0

/-- Half open cubes of side `2 ^ (-m)`; they cover `[0, 2 ^ m) ^ d`. -/
private def cube (m : ℕ) (I : Fin d → Fin (4 ^ m)) : Set (E d) :=
  {x | ∀ i, ((I i : ℕ) : ℝ) / 2 ^ m ≤ x i ∧ x i < (((I i : ℕ) : ℝ) + 1) / 2 ^ m}

/-- Averages over cubes of the conjugated resolvent of the `n`-th box, on step functions. -/
private def Mat (q : E d → E d → ℝ → E d → Measure (E d)) (Θ : E d → ℝ) (l : ℝ) (n m : ℕ) :
    Matrix (Fin d → Fin (4 ^ m)) (Fin d → Fin (4 ^ m)) ℝ := fun I J =>
  ((2 : ℝ) ^ m) ^ d * ∫ x in cube m I ∩ box (lo d n) (hi d n), Real.exp (-Θ x) *
    Rq (q (lo d n) (hi d n)) l
      ((cube m J ∩ box (lo d n) (hi d n)).indicator fun y => Real.exp (Θ y)) x

/-- Complex eigenvalues of a real matrix, with algebraic multiplicity. -/
private def eigs {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : Multiset ℂ :=
  (M.map (algebraMap ℝ ℂ)).charpoly.roots

/-- Residual of the eigenvalue equation `½ Δ u + c · ∇ u = ν u`. -/
private def Res (c : E d → E d) (ν : ℂ) (u : E d → ℂ) (x : E d) : ℂ :=
  (∑ i, (pd i (pd i u) x / 2 + (c x i : ℂ) * pd i u x)) - ν * u x

/-- Smooth approximation of a solution, locally uniform together with the residual. -/
private def Appr (c : E d → E d) (ν : ℂ) (u : E d → ℂ) : Prop :=
  ∀ a b : E d, (∀ i, 0 < a i) → ∃ U : ℕ → E d → ℂ, (∀ j, ContDiff ℝ ∞ (U j)) ∧
    TendstoUniformlyOn U u atTop (Icc a b) ∧
    TendstoUniformlyOn (fun j => Res c ν (U j)) 0 atTop (Icc a b)

/-- Euclidean length. -/
private def nr (x : E d) : ℝ := √(∑ i, x i ^ 2)

/-- Vanishing to infinite order in the mean square sense. -/
private def Flat (u : E d → ℂ) (x₀ : E d) : Prop :=
  ∀ m : ℕ, ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r ≤ r₀ →
    ∫ x in {x | nr (x - x₀) < r}, ‖u x‖ ^ 2 ≤ C * r ^ m

/-- Paths that stay in `O` up to time `t`. -/
private def stay (O : Set (E d)) (t : ℝ≥0) : Set (Path d) := {w | ∀ r ≤ t, w r ∈ O}

/-- The generator in the original coordinates, on the open orthant. -/
private def gen (a : Fin d → ℝ → ℝ) (b : E d → E d) (f : E d → ℝ) (z : E d) : ℝ :=
  ∑ i, (b z i * pd i f z + a i (z i) * pd i (pd i f) z / 2)

/-- One dimensional change of variable `∫₀ˢ A⁻¹ᐟ²`. -/
private def psi (A : ℝ → ℝ) (s : ℝ) : ℝ := ∫ u in (0 : ℝ)..s, (√(A u))⁻¹

/-- Inverse of `psi` on the positive half line. -/
private def phi (A : ℝ → ℝ) : ℝ → ℝ := Function.invFunOn (psi A) (Ioi 0)

/-- Coordinatewise change of variable. -/
private def Psi (a : Fin d → ℝ → ℝ) (z : E d) : E d := fun i => psi (a i) (z i)

/-- Inverse change of variable. -/
private def Phi (a : Fin d → ℝ → ℝ) (x : E d) : E d := fun i => phi (a i) (x i)

/-- The drift in the new coordinates. -/
private def drift (a : Fin d → ℝ → ℝ) (b : E d → E d) (x : E d) : E d := fun i =>
  b (Phi a x) i / √(a i (Phi a x i)) - deriv (a i) (Phi a x i) / (4 * √(a i (Phi a x i)))

open Classical in
/-- Law at time `t` in the new coordinates, killed off the orthant. -/
private def PP (P : orthant d → Measure (Path d)) (a : Fin d → ℝ → ℝ) (t : ℝ) (x : E d) :
    Measure (E d) :=
  if h : Phi a x ∈ orthant d ∧ x ∈ orthant d then
    ((P ⟨Phi a x, h.1⟩).restrict {w | w t.toNNReal ∈ orthant d}).map
      fun w => Psi a (w t.toNNReal)
  else 0

open Classical in
/-- Law at time `t` in the new coordinates, killed on leaving a box. -/
private def QQ (P : orthant d → Measure (Path d)) (a : Fin d → ℝ → ℝ) (α β : E d) (t : ℝ)
    (x : E d) :
    Measure (E d) :=
  if h : Phi a x ∈ orthant d ∧ x ∈ orthant d then
    ((P ⟨Phi a x, h.1⟩).restrict (stay (orthant d ∩ Psi a ⁻¹' box α β) t.toNNReal)).map
      fun w => Psi a (w t.toNNReal)
  else 0

end

section

variable {d : ℕ}

/-- The frequency of `sn α β k` in coordinate `i`. -/
private def sin_w (α β : E d) (k : Fin d → ℕ) (i : Fin d) : ℝ := Real.pi * k i / (β i - α i)

private theorem sin_sn (α β : E d) (k : Fin d → ℕ) (x : E d) :
    sn α β k x = ∏ i, Real.sin (sin_w α β k i * (x i - α i)) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [sin_w, div_mul_eq_mul_div]

private theorem sin_ind {α β : E d} {P : (E d → ℝ) → Prop} (h1 : ∀ k, P (sn α β k)) (h0 : P 0)
    (h2 : ∀ f ∈ SS α β, ∀ g ∈ SS α β, P f → P g → P (f + g))
    (h3 : ∀ (a : ℝ), ∀ f ∈ SS α β, P f → P (a • f)) {f : E d → ℝ} (hf : f ∈ SS α β) : P f := by
  induction hf using Submodule.span_induction with
  | mem f hf => obtain ⟨k, rfl⟩ := hf; exact h1 k
  | zero => exact h0
  | add f g hf hg h h' => exact h2 f hf g hg h h'
  | smul a f hf h => exact h3 a f hf h

private theorem SS_contDiff {α β : E d} {f : E d → ℝ} (hf : f ∈ SS α β) : ContDiff ℝ ∞ f := by
  refine sin_ind (fun k => ?_) contDiff_const (fun f _ g _ h h' => h.add h')
    (fun a f _ h => h.const_smul a) hf
  exact contDiff_prod fun i _ => Real.contDiff_sin.comp (by fun_prop)

private theorem SS_zero {α β : E d} (hαβ : ∀ i, α i < β i) {f : E d → ℝ} (hf : f ∈ SS α β)
    {x : E d} (hx : x ∈ frontier (box α β)) : f x = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, x i = α i ∨ x i = β i := by
    by_contra! h
    have ho : IsOpen (box α β) := isOpen_set_pi finite_univ fun i _ => isOpen_Ioo
    have hc : x ∈ Icc α β := by
      refine closure_minimal (fun y hy => ?_) isClosed_Icc hx.1
      exact ⟨fun i => (hy i trivial).1.le, fun i => (hy i trivial).2.le⟩
    refine hx.2 (ho.interior_eq.symm ▸ fun i _ => ⟨?_, ?_⟩)
    · exact lt_of_le_of_ne (hc.1 i) (h i).1.symm
    · exact lt_of_le_of_ne (hc.2 i) (h i).2
  refine sin_ind (P := fun f => f x = 0) (fun k => ?_) rfl
    (fun f _ g _ h h' => by simp [h, h']) (fun a f _ h => by simp [h]) hf
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rcases hi with hi | hi
  · simp [hi]
  · rw [hi, mul_div_cancel_right₀ _ (sub_pos.2 (hαβ i)).ne', mul_comm, Real.sin_nat_mul_pi]

/-- Folding a point of the line into `[0, 1]`. -/
private theorem sin_fold (u : ℝ) : ∃ v ∈ Icc (0 : ℝ) 1, ∃ e : ℝ, |e| = 1 ∧
    ∀ k : ℕ, Real.sin (Real.pi * k * u) = e * Real.sin (Real.pi * k * v) := by
  have hs (k : ℕ) (n : ℤ) (v : ℝ) :
      Real.sin (Real.pi * k * (v + 2 * n)) = Real.sin (Real.pi * k * v) := by
    rw [← Real.sin_add_int_mul_two_pi (Real.pi * k * v) (k * n)]
    push_cast; ring_nf
  have h0 := Int.floor_le (u / 2)
  have h1 := Int.lt_floor_add_one (u / 2)
  by_cases h : u - 2 * ⌊u / 2⌋ ≤ 1
  · refine ⟨u - 2 * ⌊u / 2⌋, ⟨by linarith, h⟩, 1, abs_one, fun k => ?_⟩
    rw [one_mul, ← hs k ⌊u / 2⌋ (u - _), sub_add_cancel]
  · refine ⟨2 - (u - 2 * ⌊u / 2⌋), ⟨by linarith, by linarith⟩, -1, by simp, fun k => ?_⟩
    rw [neg_one_mul, ← Real.sin_neg, ← mul_neg, ← hs k (⌊u / 2⌋ + 1) (-_)]
    push_cast; ring_nf

private theorem SS_bound {α β : E d} (hαβ : ∀ i, α i < β i) {f : E d → ℝ} (hf : f ∈ SS α β) {M : ℝ}
    (hM : ∀ x ∈ box α β, |f x| ≤ M) (x : E d) : |f x| ≤ M := by
  choose v hv e he h using fun i => sin_fold ((x i - α i) / (β i - α i))
  have hl (i) : 0 < β i - α i := sub_pos.2 (hαβ i)
  have key : f x = (∏ i, e i) * f (fun i => α i + (β i - α i) * v i) := by
    refine sin_ind (P := fun f => f x = (∏ i, e i) * f (fun i => α i + (β i - α i) * v i))
      (fun k => ?_) (by simp) (fun f _ g _ h h' => by simp [h, h', mul_add])
      (fun a f _ h => by simp [h, mul_left_comm]) hf
    rw [sn, sn, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_div_assoc, h i, add_sub_cancel_left, mul_div_assoc, mul_div_cancel_left₀ _ (hl i).ne']
  rw [key, abs_mul, Finset.abs_prod, Finset.prod_eq_one fun i _ => he i, one_mul]
  have hc : closure (box α β) = Icc α β := by
    rw [box, closure_pi_set, ← pi_univ_Icc]
    exact pi_congr rfl fun i _ => closure_Ioo (hαβ i).ne
  refine le_on_closure hM (SS_contDiff hf).continuous.abs.continuousOn continuousOn_const ?_
  rw [hc]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · exact le_add_of_nonneg_right (mul_nonneg (hl i).le (hv i).1)
  · change α i + (β i - α i) * v i ≤ β i
    nlinarith [hl i, (hv i).2]

/-- Partial derivatives of products of functions of one variable. -/
private theorem sin_pd (g : Fin d → ℝ → ℝ) (hg : ∀ j, Differentiable ℝ (g j)) (i : Fin d) :
    pd i (fun x : E d => ∏ j, g j (x j)) =
      fun x => ∏ j, Function.update g i (deriv (g i)) j (x j) := by
  ext x
  have h1 : DifferentiableAt ℝ (fun x : E d => ∏ j, g j (x j)) x := by fun_prop
  have h2 := h1.hasFDerivAt.comp_hasDerivAt_of_eq (x i) (hasDerivAt_update x i (x i))
    (Function.update_eq_self i x).symm
  have h3 : HasDerivAt (fun s => g i s * ∏ j ∈ Finset.univ.erase i, g j (x j))
      (deriv (g i) (x i) * ∏ j ∈ Finset.univ.erase i, g j (x j)) (x i) :=
    (hg i).differentiableAt.hasDerivAt.mul_const _
  have h4 : (fun x : E d => ∏ j, g j (x j)) ∘ Function.update x i =
      fun s => g i s * ∏ j ∈ Finset.univ.erase i, g j (x j) := by
    ext s
    rw [Function.comp_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h4] at h2
  rw [pd, h2.unique h3, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem sin_pd_sn (α β : E d) (k : Fin d → ℕ) (i : Fin d) :
    pd i (sn α β k) = fun x => ∏ j, Function.update
      (fun j s => Real.sin (sin_w α β k j * (s - α j))) i
      (fun s => sin_w α β k i * Real.cos (sin_w α β k i * (s - α i))) j (x j) := by
  rw [funext (sin_sn α β k),
    sin_pd (fun j s => Real.sin (sin_w α β k j * (s - α j))) (fun j => by fun_prop)]
  have h (s : ℝ) := (((hasDerivAt_id s).sub_const (α i)).const_mul (sin_w α β k i)).sin.deriv
  simp only [id, mul_one] at h
  simp only [funext h, mul_comm (Real.cos _)]

private theorem lap_sn (α β : E d) (k : Fin d → ℕ) (x : E d) :
    ∑ i, pd i (pd i (sn α β k)) x / 2 = -lam α β k * sn α β k x := by
  rw [lam, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sin_pd_sn, sin_pd, Function.update_idem, Function.update_self]
  · have h (s : ℝ) := ((((hasDerivAt_id s).sub_const (α i)).const_mul
      (sin_w α β k i)).cos.const_mul (sin_w α β k i)).deriv
    simp only [id] at h
    rw [funext h, sin_sn]
    simp only []
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
      ← Finset.mul_prod_erase _ (fun j => Real.sin _) (Finset.mem_univ i),
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
    rw [← sin_w]
    ring
  · intro j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]; fun_prop
    · rw [Function.update_of_ne hj]; fun_prop

end

section

variable {d : ℕ}

private instance sin_gau_prob : IsProbabilityMeasure (gau d) := by unfold gau; infer_instance

private theorem sin_gauss_exp (z : ℂ) :
    ∫ y : ℝ, Complex.exp (z * y) ∂ProbabilityTheory.gaussianReal 0 1 = Complex.exp (z ^ 2 / 2) := by
  simpa [ProbabilityTheory.complexMGF] using
    ProbabilityTheory.complexMGF_id_gaussianReal (μ := 0) (v := 1) z

private theorem sin_gauss_mul_exp (z : ℂ) :
    ∫ y : ℝ, (y : ℂ) * Complex.exp (z * y) ∂ProbabilityTheory.gaussianReal 0 1 =
      z * Complex.exp (z ^ 2 / 2) := by
  have h := ProbabilityTheory.hasDerivAt_complexMGF (X := id)
    (μ := ProbabilityTheory.gaussianReal 0 1) (z := z) (by simp)
  rw [funext fun z => ProbabilityTheory.complexMGF_id_gaussianReal (μ := 0) (v := 1) z] at h
  have h' := ((((hasDerivAt_id z).pow 2).div_const 2)).cexp
  refine (h.unique (by simpa using h')).trans ?_
  ring

private theorem sin_id_int : Integrable (fun y : ℝ => y) (ProbabilityTheory.gaussianReal 0 1) :=
  memLp_one_iff_integrable.1 (ProbabilityTheory.memLp_id_gaussianReal 1)

private theorem sin_im {g : ℝ → ℝ} (hg : Integrable g (ProbabilityTheory.gaussianReal 0 1))
    (o a s : ℝ) : ∫ y, g y * Real.sin (o * (a + s * y)) ∂ProbabilityTheory.gaussianReal 0 1 =
      (Complex.exp ((o * a : ℝ) * Complex.I) * ∫ y : ℝ, (g y : ℂ) *
        Complex.exp ((o * s : ℝ) * Complex.I * y) ∂ProbabilityTheory.gaussianReal 0 1).im := by
  have h1 (y : ℝ) : Complex.exp ((o * s : ℝ) * Complex.I * y) =
      Complex.exp ((o * s * y : ℝ) * Complex.I) := by push_cast; ring_nf
  have hi : Integrable (fun y : ℝ => (g y : ℂ) * Complex.exp ((o * s : ℝ) * Complex.I * y))
      (ProbabilityTheory.gaussianReal 0 1) :=
    hg.ofReal.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun y => by
      rw [h1, Complex.norm_exp_ofReal_mul_I])
  rw [← integral_const_mul, ← Complex.imCLM_apply,
    ← Complex.imCLM.integral_comp_comm (hi.const_mul _)]
  congr! 2 with y
  rw [mul_left_comm, h1, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.imCLM_apply,
    Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  ring_nf

/-- Gaussian average of a sine. -/
private theorem sin_gauss_sin (o a s : ℝ) :
    ∫ y, Real.sin (o * (a + s * y)) ∂ProbabilityTheory.gaussianReal 0 1 =
      Real.exp (-(o * s) ^ 2 / 2) * Real.sin (o * a) := by
  have h := sin_im (integrable_const 1) o a s
  simp only [one_mul, Complex.ofReal_one, sin_gauss_exp] at h
  rw [h, mul_pow, Complex.I_sq, mul_neg_one, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    show ((-(o * s) ^ 2 : ℝ) : ℂ) / 2 = ((-(o * s) ^ 2 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_exp, Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im, mul_comm]

/-- Gaussian average of a sine times the variable. -/
private theorem sin_gauss_mul_sin (o a s : ℝ) :
    ∫ y, y * Real.sin (o * (a + s * y)) ∂ProbabilityTheory.gaussianReal 0 1 =
      s * (Real.exp (-(o * s) ^ 2 / 2) * (o * Real.cos (o * a))) := by
  rw [sin_im sin_id_int, sin_gauss_mul_exp, mul_pow, Complex.I_sq, mul_neg_one,
    ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    show ((-(o * s) ^ 2 : ℝ) : ℂ) / 2 = ((-(o * s) ^ 2 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_exp, ← mul_assoc, Complex.im_mul_ofReal, mul_left_comm,
    Complex.im_ofReal_mul, Complex.mul_I_im, Complex.exp_ofReal_mul_I_re]
  ring

private theorem sin_lam (α β : E d) (k : Fin d → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-lam α β k * t) = ∏ i, Real.exp (-(sin_w α β k i * √t) ^ 2 / 2) := by
  rw [lam, ← Finset.sum_neg_distrib, Finset.sum_mul, Real.exp_sum]
  congr! 2 with i _
  rw [mul_pow, Real.sq_sqrt ht, sin_w]
  ring

private theorem heat_sn (α β : E d) (k : Fin d → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    heat t (sn α β k) = fun x => Real.exp (-lam α β k * t) * sn α β k x := by
  ext x
  have h (y : E d) : sn α β k (x + √t • y) =
      ∏ i, Real.sin (sin_w α β k i * (x i - α i + √t * y i)) := by
    rw [sin_sn]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_right_comm]
  rw [heat, funext h, gau, integral_fintype_prod_eq_prod
    (fun i s => Real.sin (sin_w α β k i * (x i - α i + √t * s)))]
  simp only [sin_gauss_sin, Finset.prod_mul_distrib, ← sin_lam α β k ht, ← sin_sn]

private theorem sin_bdd {α β : E d} {f : E d → ℝ} (hf : f ∈ SS α β) : ∃ C : ℝ, ∀ x, |f x| ≤ C := by
  refine sin_ind (P := fun f => ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (fun k => ⟨1, fun x => ?_⟩) ⟨0, by simp⟩ ?_ ?_ hf
  · rw [sn, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => Real.abs_sin_le_one _
  · rintro f _ g _ ⟨C, h⟩ ⟨D, h'⟩
    exact ⟨C + D, fun x => (abs_add_le _ _).trans (add_le_add (h x) (h' x))⟩
  · rintro a f _ ⟨C, h⟩
    refine ⟨|a| * C, fun x => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg a)

private theorem sin_int {α β : E d} {f : E d → ℝ} (hf : f ∈ SS α β) (t : ℝ) (x : E d) {g : E d → ℝ}
    (hg : Integrable g (gau d)) : Integrable (fun y => g y * f (x + √t • y)) (gau d) := by
  obtain ⟨C, hC⟩ := sin_bdd hf
  have := (SS_contDiff hf).continuous
  exact hg.mul_bdd (c := C) (by fun_prop) (ae_of_all _ fun y => hC _)

private theorem heat_add {α β : E d} {f g : E d → ℝ} (hf : f ∈ SS α β) (hg : g ∈ SS α β) (a t : ℝ) :
    heat t (a • f + g) = a • heat t f + heat t g := by
  ext x
  have h1 := sin_int hf t x (integrable_const (1 : ℝ))
  have h2 := sin_int hg t x (integrable_const (1 : ℝ))
  simp only [one_mul] at h1 h2
  simp only [heat, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_add (h1.const_mul a) h2, integral_const_mul]

private theorem heat_mem {α β : E d} {f : E d → ℝ} (hf : f ∈ SS α β) {t : ℝ} (ht : 0 ≤ t) :
    heat t f ∈ SS α β := by
  have h0 : heat t (0 : E d → ℝ) = 0 := by ext; simp [heat]
  refine sin_ind (P := fun f => heat t f ∈ SS α β) (fun k => ?_) (h0.symm ▸ zero_mem (SS α β))
    (fun f hf g hg h h' => ?_) (fun a f hf h => ?_) hf
  · rw [heat_sn α β k ht]
    exact (SS α β).smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [← one_smul ℝ f, heat_add hf hg, one_smul]
    exact add_mem h h'
  · rw [← add_zero (a • f), heat_add hf (zero_mem _), h0, add_zero]
    exact (SS α β).smul_mem a h

private theorem heat_close {α β : E d} {f : E d → ℝ} (hf : f ∈ SS α β) :
    ∃ C : ℝ, ∀ t, 0 ≤ t → ∀ x, |heat t f x - f x| ≤ C * t := by
  refine sin_ind (P := fun f => ∃ C : ℝ, ∀ t, 0 ≤ t → ∀ x, |heat t f x - f x| ≤ C * t)
    (fun k => ?_) ⟨0, by simp [heat]⟩ ?_ ?_ hf
  · obtain ⟨C, hC⟩ := sin_bdd (Submodule.subset_span ⟨k, rfl⟩ : sn α β k ∈ SS α β)
    have hl : 0 ≤ lam α β k := Finset.sum_nonneg fun i _ => by positivity
    refine ⟨lam α β k * C, fun t ht x => ?_⟩
    have h1 := Real.add_one_le_exp (-lam α β k * t)
    have h2 : Real.exp (-lam α β k * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    rw [heat_sn α β k ht, ← sub_one_mul, abs_mul, mul_right_comm]
    refine mul_le_mul (abs_le.2 ⟨?_, ?_⟩) (hC x) (abs_nonneg _) (by positivity)
    · linarith
    · nlinarith
  · rintro f hf g hg ⟨C, h⟩ ⟨D, h'⟩
    refine ⟨C + D, fun t ht x => ?_⟩
    have e := congrFun (heat_add hf hg 1 t) x
    simp only [one_smul, Pi.add_apply] at e
    rw [e, Pi.add_apply, add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h t ht x) (h' t ht x))
  · rintro a f hf ⟨C, h⟩
    refine ⟨|a| * C, fun t ht x => ?_⟩
    have e : heat t (a • f) x = a * heat t f x := integral_const_mul _ _
    rw [e, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h t ht x) (abs_nonneg a)

private theorem sin_abs_le (i : Fin d) : ∫ y : E d, |y i| ∂gau d ≤ 1 := by
  have h2 := (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hv := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := 1)
  rw [ProbabilityTheory.variance_of_integral_eq_zero aemeasurable_id
    (by simp)] at hv
  simp only [id, NNReal.coe_one] at h2 hv
  have e : ∫ y : E d, |y i| ∂gau d = _ :=
    integral_comp_eval (X := fun _ : Fin d => ℝ) (f := fun s : ℝ => |s|) (by fun_prop)
  rw [e]
  have : ∫ y : ℝ, |y| ∂ProbabilityTheory.gaussianReal 0 1 ≤
      ∫ y : ℝ, (1 + y ^ 2) / 2 ∂ProbabilityTheory.gaussianReal 0 1 := by
    refine integral_mono sin_id_int.abs (((integrable_const 1).add h2).div_const 2) fun y => ?_
    have := sq_nonneg (|y| - 1)
    rw [sub_sq, sq_abs] at this
    simp only
    linarith
  rw [integral_div, integral_add (integrable_const 1) h2, hv] at this
  simpa using this

/-- Gaussian integration by parts for the heat operator. -/
private theorem sin_ibp {α β : E d} {f : E d → ℝ} (hf : f ∈ SS α β) {t : ℝ} (ht : 0 ≤ t) (i : Fin d)
    (x : E d) : √t * pd i (heat t f) x = ∫ y, y i * f (x + √t • y) ∂gau d := by
  have hi : Integrable (fun y : E d => y i) (gau d) := integrable_eval sin_id_int
  have hd {f : E d → ℝ} (hf : f ∈ SS α β) : DifferentiableAt ℝ (heat t f) x :=
    (SS_contDiff (heat_mem hf ht)).differentiable (by simp) x
  refine sin_ind (P := fun f => √t * pd i (heat t f) x = ∫ y, y i * f (x + √t • y) ∂gau d)
    (fun k => ?_) ?_ (fun f hf g hg h h' => ?_) (fun a f hf h => ?_) hf
  · have h (y : E d) : y i * sn α β k (x + √t • y) = ∏ j, Function.update
        (fun j s => Real.sin (sin_w α β k j * (x j - α j + √t * s))) i
        (fun s => s * Real.sin (sin_w α β k i * (x i - α i + √t * s))) j (y j) := by
      rw [sin_sn, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_right_comm]
      · refine Finset.prod_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_right_comm]
    have hp : pd i (heat t (sn α β k)) x = Real.exp (-lam α β k * t) * pd i (sn α β k) x := by
      have hs := (SS_contDiff (Submodule.subset_span ⟨k, rfl⟩ : sn α β k ∈ SS α β))
      rw [heat_sn α β k ht, pd, fderiv_const_mul (hs.differentiable (by simp) x)]
      rfl
    rw [funext h, gau, integral_fintype_prod_eq_prod, hp, sin_lam α β k ht, sin_pd_sn]
    simp only [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    rw [sin_gauss_mul_sin, mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
      Function.update_of_ne (Finset.ne_of_mem_erase hj), sin_gauss_sin]
  · have h0 : heat t (0 : E d → ℝ) = 0 := by ext; simp [heat]
    simp [h0, pd]
  · have e := heat_add hf hg 1 t
    simp only [one_smul] at e
    rw [e, pd, fderiv_add (hd hf) (hd hg)]
    simp only [Pi.add_apply, mul_add, add_apply]
    rw [integral_add (sin_int hf t x hi) (sin_int hg t x hi), ← h, ← h', pd, pd]
  · have e : heat t (a • f) = a • heat t f := funext fun x => integral_const_mul _ _
    rw [e, pd, fderiv_const_smul (hd hf)]
    simp only [Pi.smul_apply, smul_apply, smul_eq_mul, mul_left_comm _ a]
    rw [integral_const_mul, ← h, pd]

private theorem heat_grad {α β : E d} (hαβ : ∀ i, α i < β i) {f : E d → ℝ} (hf : f ∈ SS α β)
    {t : ℝ} (ht : 0 < t) {M : ℝ} (hM : ∀ x ∈ box α β, |f x| ≤ M) (i : Fin d) (x : E d) :
    |pd i (heat t f) x| ≤ M / √t := by
  have hb := SS_bound hαβ hf hM
  have hi : Integrable (fun y : E d => y i) (gau d) := integrable_eval sin_id_int
  have hs := Real.sqrt_pos.2 ht
  have e : √t * |pd i (heat t f) x| = |√t * pd i (heat t f) x| := by
    rw [abs_mul, abs_of_pos hs]
  rw [le_div_iff₀' hs, e, sin_ibp hf ht.le]
  calc |∫ y, y i * f (x + √t • y) ∂gau d| ≤ ∫ y : E d, |y i| * M ∂gau d :=
        norm_integral_le_of_norm_le (hi.abs.mul_const M) (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hb (x + √t • y)) (abs_nonneg _))
    _ ≤ M := by
        rw [integral_mul_const]
        exact mul_le_of_le_one_left ((abs_nonneg _).trans (hb 0)) (sin_abs_le i)

end

section

/-! Symmetry of the heat operator on sine functions. -/

variable {d : ℕ}

private theorem den_orth {a b : ℝ} (hab : a < b) {k l : ℕ} (hkl : k ≠ l) :
    ∫ x in Ioo a b, Real.sin (Real.pi * k * (x - a) / (b - a)) *
      Real.sin (Real.pi * l * (x - a) / (b - a)) = 0 := by
  have hb : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have h1 : (k : ℝ) - l ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hkl)
  have h2 : (k : ℝ) + l ≠ 0 := by
    have : k + l ≠ 0 := by omega
    exact_mod_cast this
  have hp := Real.pi_ne_zero
  have key : ∀ e : ℝ, e ≠ 0 → ∀ x : ℝ, HasDerivAt
      (fun x => (b - a) / (2 * (Real.pi * e)) * Real.sin (Real.pi * e * (x - a) / (b - a)))
      (Real.cos (Real.pi * e * (x - a) / (b - a)) / 2) x := fun e he x => by
    have := ((((hasDerivAt_id' x).sub_const a).const_mul (Real.pi * e)).div_const (b - a)).sin
    convert this.const_mul ((b - a) / (2 * (Real.pi * e))) using 1
    field_simp
  have hd := fun x => (key _ h1 x).sub (key _ h2 x)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_congr (g := fun x => _ - _) (fun x _ => ?_),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · have e1 := Real.sin_int_mul_pi (k - l)
    have e2 := Real.sin_int_mul_pi (k + l)
    push_cast at e1 e2
    simp [mul_div_cancel_right₀ _ hb, mul_comm Real.pi, e1, e2]
  · have e1 : Real.pi * ((k : ℝ) - l) * (x - a) / (b - a) =
      Real.pi * k * (x - a) / (b - a) - Real.pi * l * (x - a) / (b - a) := by ring
    have e2 : Real.pi * ((k : ℝ) + l) * (x - a) / (b - a) =
      Real.pi * k * (x - a) / (b - a) + Real.pi * l * (x - a) / (b - a) := by ring
    simp only [e1, e2, Real.cos_sub, Real.cos_add]
    ring

private theorem den_sn_orth {α β : E d} (hαβ : ∀ i, α i < β i) {k l : Fin d → ℕ} (hkl : k ≠ l) :
    ∫ x in box α β, sn α β k x * sn α β l x = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hkl
  simp only [sn, ← Finset.prod_mul_distrib, box]
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod
    (fun i x => Real.sin (Real.pi * k i * (x - α i) / (β i - α i)) *
      Real.sin (Real.pi * l i * (x - α i) / (β i - α i)))]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (den_orth (hαβ i) hi)

private theorem den_int {α β : E d} {f : E d → ℝ} (hf : Continuous f) :
    IntegrableOn f (box α β) :=
  (hf.integrableOn_Icc (a := α) (b := β)).mono_set fun _ hx =>
    ⟨fun i => (hx i trivial).1.le, fun i => (hx i trivial).2.le⟩

private theorem den_heat_zero (t : ℝ) : heat t (0 : E d → ℝ) = 0 := by
  ext x
  simp [heat]

private theorem den_heat_smul {α β : E d} {f : E d → ℝ} (hf : f ∈ SS α β) (a t : ℝ) :
    heat t (a • f) = a • heat t f := by
  have := heat_add hf (zero_mem _) a t
  rwa [den_heat_zero, add_zero, add_zero] at this

private theorem den_heat_add {α β : E d} {f g : E d → ℝ} (hf : f ∈ SS α β) (hg : g ∈ SS α β)
    (t : ℝ) :
    heat t (f + g) = heat t f + heat t g := by
  simpa using heat_add hf hg 1 t

private theorem heat_symm {α β : E d} (hαβ : ∀ i, α i < β i) {f g : E d → ℝ} (hf : f ∈ SS α β)
    (hg : g ∈ SS α β) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in box α β, f x * heat t g x = ∫ x in box α β, heat t f x * g x := by
  have hi : ∀ {u v : E d → ℝ}, u ∈ SS α β → v ∈ SS α β →
      Integrable (fun x => u x * v x) (volume.restrict (box α β)) := fun hu hv =>
    den_int ((SS_contDiff hu).continuous.mul (SS_contDiff hv).continuous)
  induction hf using Submodule.span_induction with
  | zero => simp [den_heat_zero]
  | add u v hu hv h1 h2 =>
    rw [den_heat_add hu hv]
    simp only [Pi.add_apply, add_mul]
    rw [integral_add (hi hu (heat_mem hg ht)) (hi hv (heat_mem hg ht)),
      integral_add (hi (heat_mem hu ht) hg) (hi (heat_mem hv ht) hg), h1, h2]
  | smul a u hu h1 =>
    rw [den_heat_smul hu]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, h1]
  | mem u hu =>
    obtain ⟨k, rfl⟩ := hu
    have hk : sn α β k ∈ SS α β := Submodule.subset_span ⟨k, rfl⟩
    induction hg using Submodule.span_induction with
    | zero => simp [den_heat_zero]
    | add u v hu hv h1 h2 =>
      rw [den_heat_add hu hv]
      simp only [Pi.add_apply, mul_add]
      rw [integral_add (hi hk (heat_mem hu ht)) (hi hk (heat_mem hv ht)),
        integral_add (hi (heat_mem hk ht) hu) (hi (heat_mem hk ht) hv), h1, h2]
    | smul a u hu h1 =>
      rw [den_heat_smul hu]
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, integral_const_mul, h1]
    | mem u hu =>
      obtain ⟨l, rfl⟩ := hu
      rw [heat_sn α β k ht, heat_sn α β l ht]
      rcases eq_or_ne k l with rfl | hkl
      · simp only [mul_comm]
      · simp only [mul_left_comm (sn α β k _), mul_assoc, integral_const_mul,
          den_sn_orth hαβ hkl, mul_zero]

end

section

/-! Density of the sine functions. -/

variable {d : ℕ}

private theorem den_mul_cos {α β : E d} (i : Fin d) {f : E d → ℝ} (hf : f ∈ SS α β) :
    (fun x => Real.cos (Real.pi * (x i - α i) / (β i - α i)) * f x) ∈ SS α β := by
  induction hf using Submodule.span_induction with
  | zero =>
    convert (SS α β).zero_mem using 1
    ext x
    simp
  | add u v _ _ h1 h2 =>
    convert add_mem h1 h2 using 1
    ext x
    simp [mul_add]
  | smul a u _ h1 =>
    convert (SS α β).smul_mem a h1 using 1
    ext x
    simp [mul_left_comm]
  | mem u hu =>
    obtain ⟨k, rfl⟩ := hu
    have hm : ∀ l, sn α β l ∈ SS α β := fun l => Submodule.subset_span ⟨l, rfl⟩
    have hs : ∀ l x, sn α β l x = Real.sin (Real.pi * l i * (x i - α i) / (β i - α i)) *
        ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * l j * (x j - α j) / (β j - α j)) :=
      fun l x => (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have hu : ∀ (n : ℕ) x, sn α β (Function.update k i n) x =
        Real.sin (Real.pi * n * (x i - α i) / (β i - α i)) *
        ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * k j * (x j - α j) / (β j - α j)) :=
      fun n x => by
        rw [hs, Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rcases Nat.eq_zero_or_pos (k i) with h0 | h0
    · convert (SS α β).zero_mem using 1
      ext x
      simp [hs k x, h0]
    · convert (SS α β).smul_mem (1 / 2 : ℝ) (add_mem (hm (Function.update k i (k i + 1)))
        (hm (Function.update k i (k i - 1)))) using 1
      ext x
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hu, hs k x]
      push_cast [Nat.cast_sub (show 1 ≤ k i from h0)]
      have e1 : Real.pi * ((k i : ℝ) + 1) * (x i - α i) / (β i - α i) =
        Real.pi * k i * (x i - α i) / (β i - α i) + Real.pi * (x i - α i) / (β i - α i) := by
          ring
      have e2 : Real.pi * ((k i : ℝ) - 1) * (x i - α i) / (β i - α i) =
        Real.pi * k i * (x i - α i) / (β i - α i) - Real.pi * (x i - α i) / (β i - α i) := by
          ring
      rw [e1, e2, Real.sin_add, Real.sin_sub]
      ring

private theorem den_angle {α β : E d} (hαβ : ∀ i, α i < β i) {x : E d} (hx : x ∈ Icc α β)
    (i : Fin d) :
    Real.pi * (x i - α i) / (β i - α i) ∈ Icc 0 Real.pi := by
  have h := sub_pos.2 (hαβ i)
  have h1 := sub_nonneg.2 (hx.1 i)
  refine ⟨by positivity, (div_le_iff₀ h).2 ?_⟩
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hx.2 i) _) Real.pi_pos.le

private theorem SS_dense {α β : E d} (hαβ : ∀ i, α i < β i) {h : E d → ℝ} (hc : Continuous h)
    (hs : HasCompactSupport h) (ht : tsupport h ⊆ box α β) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ SS α β, ∀ x ∈ box α β, |g x - h x| ≤ ε := by
  have _ := hs
  have h1 : sn α β (fun _ => 1) ∈ SS α β := Submodule.subset_span ⟨_, rfl⟩
  have hpos : ∀ x ∈ box α β, sn α β (fun _ => 1) x ≠ 0 := fun x hx =>
    Finset.prod_ne_zero_iff.2 fun i _ => by
      have h2 := sub_pos.2 (hx i trivial).1
      have h3 := sub_pos.2 (hαβ i)
      refine (Real.sin_pos_of_pos_of_lt_pi ?_ ((div_lt_iff₀ h3).2 ?_)).ne'
      · simpa using by positivity
      · simpa only [Nat.cast_one, mul_one] using
          mul_lt_mul_of_pos_left (sub_lt_sub_right (hx i trivial).2 (α i)) Real.pi_pos
  let G : E d → ℝ := fun x => h x / sn α β (fun _ => 1) x
  have hG : Continuous G := continuous_of_tsupport fun x hx => by
    have hx' : x ∈ tsupport h := by
      refine closure_mono (fun y hy => ?_) hx
      exact fun h0 => hy (by simp [G, h0])
    exact hc.continuousAt.div (SS_contDiff h1).continuous.continuousAt (hpos x (ht hx'))
  have hci : ∀ i, Continuous fun x : Icc α β => x.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  let e : Fin d → C(Icc α β, ℝ) := fun i =>
    ⟨fun x => Real.cos (Real.pi * (x.1 i - α i) / (β i - α i)),
      Real.continuous_cos.comp ((((hci i).sub continuous_const).const_mul _).div_const _)⟩
  have hsep : (Algebra.adjoin ℝ (Set.range e)).SeparatesPoints := fun x y hxy => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (Subtype.coe_ne_coe.2 hxy)
    refine ⟨e i, ⟨e i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩, fun hE => hi ?_⟩
    have := Real.injOn_cos (den_angle hαβ x.2 i) (den_angle hαβ y.2 i) hE
    have h3 := (sub_pos.2 (hαβ i)).ne'
    field_simp at this
    linarith
  have hA : ∀ p ∈ Algebra.adjoin ℝ (Set.range e), ∀ f ∈ SS α β,
      ∃ P ∈ SS α β, ∀ x : Icc α β, P x = p x * f x := fun p hp => by
    induction hp using Algebra.adjoin_induction with
    | mem p hp =>
      obtain ⟨i, rfl⟩ := hp
      exact fun f hf => ⟨_, den_mul_cos i hf, fun x => rfl⟩
    | algebraMap r => exact fun f hf => ⟨r • f, (SS α β).smul_mem r hf, fun x => rfl⟩
    | add p q _ _ hp hq =>
      intro f hf
      obtain ⟨P, hP, hP'⟩ := hp f hf
      obtain ⟨Q, hQ, hQ'⟩ := hq f hf
      exact ⟨P + Q, add_mem hP hQ, fun x => by simp [hP', hQ', add_mul]⟩
    | mul p q _ _ hp hq =>
      intro f hf
      obtain ⟨Q, hQ, hQ'⟩ := hq f hf
      obtain ⟨P, hP, hP'⟩ := hp Q hQ
      exact ⟨P, hP, fun x => by simp [hP', hQ', mul_assoc]⟩
  obtain ⟨p, hp⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints _ hsep
    (fun x : Icc α β => G x) (by fun_prop) ε hε
  obtain ⟨P, hP, hP'⟩ := hA p p.2 _ h1
  refine ⟨P, hP, fun x hx => ?_⟩
  have hx' : x ∈ Icc α β := ⟨fun i => (hx i trivial).1.le, fun i => (hx i trivial).2.le⟩
  have e1 : h x = G x * sn α β (fun _ => 1) x := (div_mul_cancel₀ _ (hpos x hx)).symm
  have e2 : |sn α β (fun _ => 1) x| ≤ 1 := by
    rw [sn, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => Real.abs_sin_le_one _
  rw [hP' ⟨x, hx'⟩, e1, ← sub_mul, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) e2).trans (hp ⟨x, hx'⟩).le

end

section

variable {d : ℕ}

/-- Integrating factor for a linear equation in integrated form. -/
private theorem mil_ode {l T : ℝ} {N ψ : ℝ → ℝ} (hT : 0 ≤ T) (hN : IntervalIntegrable N volume 0 T)
    (hψ : IntervalIntegrable ψ volume 0 T)
    (h : ∀ t ∈ Icc 0 T, N t = N 0 + ∫ r in (0 : ℝ)..t, (-l * N r + ψ r)) :
    N T = Real.exp (-l * T) * N 0 + ∫ r in (0 : ℝ)..T, Real.exp (-l * (T - r)) * ψ r := by
  have hh : IntervalIntegrable (fun r => -l * N r + ψ r) volume 0 T := (hN.const_mul _).add hψ
  have hE : AbsolutelyContinuousOnInterval (fun t => Real.exp (l * t)) 0 T :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hd : ∀ t, HasDerivAt (fun t => Real.exp (l * t)) (Real.exp (l * t) * l) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul l).exp
  have h1 := hE.integral_deriv_mul_eq_sub
    (hh.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have h2 : ∫ t in (0 : ℝ)..T, Real.exp (l * t) * l = Real.exp (l * T) - Real.exp (l * 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h3 : ∫ t in (0 : ℝ)..T, (deriv (fun t => Real.exp (l * t)) t *
      (∫ r in (0 : ℝ)..t, (-l * N r + ψ r)) + Real.exp (l * t) *
        deriv (fun t => ∫ r in (0 : ℝ)..t, (-l * N r + ψ r)) t) =
      ∫ t in (0 : ℝ)..T, (-N 0 * (Real.exp (l * t) * l) + Real.exp (l * t) * ψ t) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hh.ae_hasDerivAt_integral] with t ht htT
    have h4 : t ∈ uIcc 0 T := uIoc_subset_uIcc htT
    rw [(hd t).deriv, (ht h4 0 (by simp)).deriv]
    have := h t (by rwa [uIcc_of_le hT] at h4)
    linear_combination (-Real.exp (l * t) * l) * this
  have h5 : IntervalIntegrable (fun t => Real.exp (l * t) * ψ t) volume 0 T :=
    hψ.continuousOn_mul (Continuous.continuousOn (by fun_prop))
  have h6 : ∫ r in (0 : ℝ)..T, Real.exp (-l * (T - r)) * ψ r =
      Real.exp (-l * T) * ∫ r in (0 : ℝ)..T, Real.exp (l * r) * ψ r := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1 with r
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  rw [h3, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) h5,
    intervalIntegral.integral_const_mul, h2] at h1
  have h7 := h T ⟨hT, le_rfl⟩
  have h8 : Real.exp (-l * T) * Real.exp (l * T) = 1 := by rw [← Real.exp_add]; simp
  simp only [mul_zero, Real.exp_zero, intervalIntegral.integral_same, sub_zero] at h1
  rw [h6]
  linear_combination h7 - Real.exp (-l * T) * h1 +
    (-N 0 - ∫ r in (0 : ℝ)..T, (-l * N r + ψ r)) * h8

private theorem mil_box_sub {α β : E d} (hα : ∀ i, 0 < α i) : Icc α β ⊆ orthant d :=
  fun _ hx i => (hα i).trans_le (hx.1 i)

private theorem mil_box_Icc {α β : E d} : box α β ⊆ Icc α β :=
  fun _ hx => ⟨fun i => (hx i trivial).1.le, fun i => (hx i trivial).2.le⟩

private theorem mil_box_meas (α β : E d) : MeasurableSet (box α β) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

private theorem mil_bdd {α β : E d} (hα : ∀ i, 0 < α i) {g : E d → ℝ}
    (hg : ContinuousOn g (orthant d)) : ∃ M, 0 ≤ M ∧ ∀ x ∈ box α β, |g x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.mono (mil_box_sub (β := β) hα))
  exact ⟨max M 0, le_max_right _ _, fun x hx => (hM x (mil_box_Icc hx)).trans (le_max_left _ _)⟩

/-- Integral against the difference of two families of measures. -/
private def mil_D (m m' : ℝ → Measure (E d)) (r : ℝ) (g : E d → ℝ) : ℝ :=
  (∫ y, g y ∂m r) - ∫ y, g y ∂m' r

/-- The drift term. -/
private def mil_dr (c : E d → E d) (f : E d → ℝ) (y : E d) : ℝ := ∑ i, c y i * pd i f y

private theorem mil_ind {α β : E d} {m : Measure (E d)} (hs : m (box α β)ᶜ = 0) (g : E d → ℝ) :
    (box α β).indicator g =ᵐ[m] g := by
  filter_upwards [show ∀ᵐ x ∂m, x ∈ box α β from hs] with x hx using indicator_of_mem hx _

private theorem mil_indm {α β : E d} (hα : ∀ i, 0 < α i) {g : E d → ℝ}
    (hg : ContinuousOn g (orthant d)) : Measurable ((box α β).indicator g) := by
  classical
  have h := (hg.mono (mil_box_Icc.trans (mil_box_sub (β := β) hα))).measurable_piecewise
    (g := (0 : E d → ℝ)) continuousOn_const (mil_box_meas α β)
  rwa [piecewise_eq_indicator] at h

private theorem mil_intg {α β : E d} (hα : ∀ i, 0 < α i) {m : Measure (E d)} [IsFiniteMeasure m]
    (hs : m (box α β)ᶜ = 0) {g : E d → ℝ} (hg : ContinuousOn g (orthant d)) :
    Integrable g m := by
  obtain ⟨M, hM0, hM⟩ := mil_bdd (β := β) hα hg
  refine Integrable.of_bound ((mil_indm hα hg).aestronglyMeasurable.congr (mil_ind hs g)) M ?_
  filter_upwards [show ∀ᵐ x ∂m, x ∈ box α β from hs] with x hx using hM x hx

private theorem mil_le {α β : E d} {m : Measure (E d)} {B : ℝ≥0} (hB : m univ ≤ B)
    (hs : m (box α β)ᶜ = 0) {g : E d → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ box α β, |g x| ≤ M) : |∫ y, g y ∂m| ≤ M * B := by
  have : IsFiniteMeasure m := ⟨hB.trans_lt ENNReal.coe_lt_top⟩
  have h : ∀ᵐ x ∂m, ‖g x‖ ≤ M := by
    filter_upwards [show ∀ᵐ x ∂m, x ∈ box α β from hs] with x hx using hM x hx
  exact (norm_integral_le_of_norm_le_const h).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_coe_of_le_coe hB) hM0)

private theorem mil_meas {α β : E d} (hα : ∀ i, 0 < α i) {m : ℝ → Measure (E d)} (hm : Measurable m)
    (hs : ∀ t, m t (box α β)ᶜ = 0) {g : E d → ℝ} (hg : ContinuousOn g (orthant d)) :
    Measurable fun t => ∫ y, g y ∂m t := by
  have h : (fun t => ∫ y, g y ∂m t) = fun t => ∫ y, (box α β).indicator g y ∂m t :=
    funext fun t => (integral_congr_ae (mil_ind (hs t) g)).symm
  rw [h]
  exact ((mil_indm hα hg).stronglyMeasurable.integral_kernel (κ := ⟨m, hm⟩)).measurable

section pair

variable {α β : E d} (hα : ∀ i, 0 < α i) {m m' : ℝ → Measure (E d)} (hm : Measurable m)
  (hm' : Measurable m') {B : ℝ≥0} (hB : ∀ t, m t univ ≤ B) (hB' : ∀ t, m' t univ ≤ B)
  (hs : ∀ t, m t (box α β)ᶜ = 0) (hs' : ∀ t, m' t (box α β)ᶜ = 0)

include hB hB' hs hs'

private theorem mil_D_le {g : E d → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x ∈ box α β, |g x| ≤ M)
    (r : ℝ) :
    |mil_D m m' r g| ≤ 2 * B * M := by
  have h1 := mil_le (hB r) (hs r) hM0 hM
  have h2 := mil_le (hB' r) (hs' r) hM0 hM
  exact (abs_sub _ _).trans (by linarith)

include hα

private theorem mil_D_lin {g h : E d → ℝ} (hg : ContinuousOn g (orthant d))
    (hh : ContinuousOn h (orthant d)) (a r : ℝ) :
    mil_D m m' r (fun y => a * g y + h y) = a * mil_D m m' r g + mil_D m m' r h := by
  have : IsFiniteMeasure (m r) := ⟨(hB r).trans_lt ENNReal.coe_lt_top⟩
  have : IsFiniteMeasure (m' r) := ⟨(hB' r).trans_lt ENNReal.coe_lt_top⟩
  unfold mil_D
  rw [integral_add ((mil_intg hα (hs r) hg).const_mul a) (mil_intg hα (hs r) hh),
    integral_add ((mil_intg hα (hs' r) hg).const_mul a) (mil_intg hα (hs' r) hh),
    integral_const_mul, integral_const_mul]
  ring

include hm hm'

private theorem mil_D_int {g : E d → ℝ} (hg : ContinuousOn g (orthant d)) (a b : ℝ) :
    IntervalIntegrable (fun r => mil_D m m' r g) volume a b := by
  obtain ⟨M, hM0, hM⟩ := mil_bdd (β := β) hα hg
  refine (intervalIntegrable_const (c := 2 * B * M)).mono_fun
    ((mil_meas hα hm hs hg).sub (mil_meas hα hm' hs' hg)).aestronglyMeasurable
    (Eventually.of_forall fun r => ?_)
  exact (mil_D_le hB hB' hs hs' hM0 hM r).trans (le_abs_self _)

end pair

end

section

variable {d : ℕ}

private theorem mil_pd_smooth {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (pd i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem mil_dr_cont {c : E d → E d} (hc : ContDiffOn ℝ 1 c (orthant d)) {f : E d → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContinuousOn (mil_dr c f) (orthant d) :=
  continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn
    hc.continuousOn).mul (mil_pd_smooth hf i).continuous.continuousOn

private theorem mil_dr_lin (c : E d → E d) {f g : E d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (a : ℝ) :
    mil_dr c (a • f + g) = fun y => a * mil_dr c f y + mil_dr c g y := by
  funext y
  have h1 := hf.differentiable (by simp) y
  have h2 := hg.differentiable (by simp) y
  simp only [mil_dr, pd, fderiv_add (h1.const_smul a) h2, fderiv_const_smul h1, Finset.mul_sum,
    ← Finset.sum_add_distrib, add_apply, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem mil_LL_sn (c : E d → E d) (α β : E d) (k : Fin d → ℕ) :
    LL c (sn α β k) = fun y => -lam α β k * sn α β k y + mil_dr c (sn α β k) y := by
  funext y
  rw [← lap_sn, mil_dr, ← Finset.sum_add_distrib]
  rfl

private theorem mild {c : E d → E d} (hc : ContDiffOn ℝ 1 c (orthant d)) {α β : E d}
    (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i) {m m' : ℝ → Measure (E d)}
    (hm : Measurable m) (hm' : Measurable m') {B : ℝ≥0} (hB : ∀ t, m t univ ≤ B)
    (hB' : ∀ t, m' t univ ≤ B) (hs : ∀ t, m t (box α β)ᶜ = 0) (hs' : ∀ t, m' t (box α β)ᶜ = 0)
    {src : ℝ → (E d → ℝ) → ℝ}
    (src_lin : ∀ r, ∀ f ∈ SS α β, ∀ g ∈ SS α β, ∀ a : ℝ,
      src r (a • f + g) = a * src r f + src r g)
    (src_cont : ∀ f ∈ SS α β, Continuous fun r => src r f) {T₀ : ℝ}
    (heq : ∀ f ∈ SS α β, ∀ t ∈ Icc 0 T₀,
      (∫ y, f y ∂m t) - ∫ y, f y ∂m' t = ((∫ y, f y ∂m 0) - ∫ y, f y ∂m' 0) +
        ∫ r in (0 : ℝ)..t, (((∫ y, LL c f y ∂m r) - ∫ y, LL c f y ∂m' r) + src r f)) :
    ∀ T ∈ Icc 0 T₀, ∀ f ∈ SS α β,
      (∫ y, f y ∂m T) - ∫ y, f y ∂m' T =
        ((∫ y, heat T f y ∂m 0) - ∫ y, heat T f y ∂m' 0) +
        ∫ r in (0 : ℝ)..T, (((∫ y, ∑ i, c y i * pd i (heat (T - r) f) y ∂m r) -
          ∫ y, ∑ i, c y i * pd i (heat (T - r) f) y ∂m' r) + src r (heat (T - r) f)) := by
  have _ := hαβ
  intro T hT f hf
  let G : (E d → ℝ) → ℝ → ℝ := fun f r =>
    mil_D m m' r (mil_dr c (heat (T - r) f)) + src r (heat (T - r) f)
  let P : (E d → ℝ) → Prop := fun f => IntervalIntegrable (G f) volume 0 T ∧
    mil_D m m' T f = mil_D m m' 0 (heat T f) + ∫ r in (0 : ℝ)..T, G f r
  have hcont : ∀ {f}, f ∈ SS α β → ContinuousOn f (orthant d) := fun hf =>
    (SS_contDiff hf).continuous.continuousOn
  have step : ∀ f ∈ SS α β, ∀ g ∈ SS α β, ∀ a : ℝ, P f → P g → P (a • f + g) := by
    intro f hf g hg a hPf hPg
    have hG : EqOn (fun r => a * G f r + G g r) (G (a • f + g)) (uIcc 0 T) := by
      intro r hr
      rw [uIcc_of_le hT.1] at hr
      have h1 := heat_mem hf (sub_nonneg.2 hr.2)
      have h2 := heat_mem hg (sub_nonneg.2 hr.2)
      simp only [G]
      rw [heat_add hf hg, src_lin r _ h1 _ h2, mil_dr_lin c (SS_contDiff h1) (SS_contDiff h2),
        mil_D_lin hα hB hB' hs hs' (mil_dr_cont hc (SS_contDiff h1))
          (mil_dr_cont hc (SS_contDiff h2))]
      ring
    refine ⟨((hPf.1.const_mul a).add hPg.1).congr (hG.mono uIoc_subset_uIcc), ?_⟩
    rw [← intervalIntegral.integral_congr hG,
      intervalIntegral.integral_add (hPf.1.const_mul a) hPg.1,
      intervalIntegral.integral_const_mul, heat_add hf hg]
    have h1 := mil_D_lin hα hB hB' hs hs' (hcont hf) (hcont hg) a T
    have h2 := mil_D_lin hα hB hB' hs hs' (hcont (heat_mem hf hT.1)) (hcont (heat_mem hg hT.1)) a 0
    refine h1.trans ?_
    rw [hPf.2, hPg.2]
    linear_combination -h2
  have base : ∀ k, P (sn α β k) := by
    intro k
    have hk : sn α β k ∈ SS α β := Submodule.subset_span ⟨k, rfl⟩
    have src0 : ∀ r, src r 0 = 0 := fun r => by
      simpa using src_lin r _ (zero_mem _) _ (zero_mem _) 1
    have hdr := mil_dr_cont hc (SS_contDiff hk)
    have hsmul : ∀ r ∈ uIcc 0 T, Real.exp (-lam α β k * (T - r)) *
        (mil_D m m' r (mil_dr c (sn α β k)) + src r (sn α β k)) = G (sn α β k) r := by
      intro r hr
      rw [uIcc_of_le hT.1] at hr
      have h1 : heat (T - r) (sn α β k) =
          Real.exp (-lam α β k * (T - r)) • sn α β k + 0 := by
        rw [heat_sn α β k (sub_nonneg.2 hr.2)]; ext; simp
      have h0 : mil_dr c (0 : E d → ℝ) = fun _ => 0 := by funext; simp [mil_dr, pd]
      have h2 : mil_D m m' r (fun _ => 0) = 0 := by simp [mil_D]
      simp only [G]
      rw [h1, src_lin r _ hk _ (zero_mem _), mil_dr_lin c (SS_contDiff hk) (g := 0) contDiff_const,
        h0,
        mil_D_lin hα hB hB' hs hs' hdr continuousOn_const, src0, h2]
      ring
    have hψ : IntervalIntegrable (fun r => mil_D m m' r (mil_dr c (sn α β k)) +
        src r (sn α β k)) volume 0 T :=
      (mil_D_int hα hm hm' hB hB' hs hs' hdr 0 T).add
        ((src_cont _ hk).intervalIntegrable 0 T)
    have hE : Continuous fun r => Real.exp (-lam α β k * (T - r)) := by fun_prop
    refine ⟨(hψ.continuousOn_mul hE.continuousOn).congr fun r hr =>
      hsmul r (uIoc_subset_uIcc hr), ?_⟩
    rw [← intervalIntegral.integral_congr hsmul, mil_ode (l := lam α β k) hT.1
      (mil_D_int hα hm hm' hB hB' hs hs' (hcont hk) 0 T) hψ ?_, heat_sn α β k hT.1]
    · congr 1
      simp only [mil_D, integral_const_mul]
      ring
    · intro t ht
      refine (heq _ hk t ⟨ht.1, ht.2.trans hT.2⟩).trans ?_
      congr 2 with r
      have h1 := mil_D_lin hα hB hB' hs hs' (hcont hk) hdr (-lam α β k) r
      rw [← mil_LL_sn] at h1
      rw [← add_assoc, ← h1]
      rfl
  have zero : P 0 := by
    have hk : sn α β 0 ∈ SS α β := Submodule.subset_span ⟨0, rfl⟩
    simpa using step _ hk _ hk (-1) (base 0) (base 0)
  refine (Submodule.span_induction (p := fun f _ => P f) ?_ zero ?_ ?_ hf).2
  · rintro _ ⟨k, rfl⟩
    exact base k
  · intro f g hf hg h1 h2
    simpa using step f hf g hg 1 h1 h2
  · intro a f hf h1
    simpa using step f hf 0 (zero_mem _) a h1 zero

end

section

/-! Total variation bounds from sine functions. -/

variable {d : ℕ}

private theorem den_box_open (α β : E d) : IsOpen (box α β) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

private theorem den_integrable {α β : E d} {m : Measure (E d)} [IsFiniteMeasure m]
    (hm : m (box α β)ᶜ = 0) {f : E d → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x ∈ box α β, |f x| ≤ B) : Integrable f m := by
  have hae : ∀ᵐ x ∂m, x ∈ box α β := mem_ae_iff.2 hm
  exact .of_bound hf.aestronglyMeasurable B (hae.mono fun x hx => by simpa using hB x hx)

/-- Bounded measurable functions are `L¹` limits of sine functions with the same bound. -/
private theorem den_approx {α β : E d} (hαβ : ∀ i, α i < β i) {m : Measure (E d)}
    [IsFiniteMeasure m]
    (hm : m (box α β)ᶜ = 0) {g : E d → ℝ} (hg : Measurable g) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x ∈ box α β, |g x| ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f ∈ SS α β, (∀ x ∈ box α β, |f x| ≤ M + δ) ∧ ∫ x, |g x - f x| ∂m ≤ δ := by
  have hae : ∀ᵐ x ∂m, x ∈ box α β := mem_ae_iff.2 hm
  have hgi := den_integrable hm hg hb
  have hN : 0 < 3 * (M + 1) := by positivity
  have hS : 0 < 3 * (m.real univ + 1) := by positivity
  obtain ⟨u, hu, hu1, huc, hui⟩ := hgi.exists_hasCompactSupport_integral_sub_le
    (show 0 < δ / 3 by positivity)
  obtain ⟨K, hKb, hK, hKm⟩ := (den_box_open α β).measurableSet.exists_isCompact_sdiff_lt
    (measure_ne_top m _) (show ENNReal.ofReal (δ / (3 * (M + 1))) ≠ 0 by
      simpa using by positivity)
  obtain ⟨χ, hχ1, hχc, hχb, hχ⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK (den_box_open α β) hKb
  let v : E d → ℝ := fun x => max (min (u x) M) (-M)
  have hv : ∀ x, |v x| ≤ M := fun x => abs_le.2
    ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
  have hvc : Continuous v := by fun_prop
  have hs : tsupport (fun x => χ x * v x) ⊆ tsupport χ := tsupport_mul_subset_left
  obtain ⟨f, hf, hfh⟩ := SS_dense hαβ (h := fun x => χ x * v x) (χ.continuous.mul hvc)
    (hχc.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans hχb)
    (show 0 < min δ (δ / (3 * (m.real univ + 1))) by positivity)
  have hw : ∀ x, |χ x * v x| ≤ M := fun x => by
    rw [abs_mul, abs_of_nonneg (hχ x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ x).2).trans (hv x)
  refine ⟨f, hf, fun x hx => ?_, ?_⟩
  · have h1 := abs_sub_abs_le_abs_sub (f x) (χ x * v x)
    linarith [hw x, (hfh x hx).trans (min_le_left _ _)]
  have hKc : MeasurableSet (box α β \ K) :=
    (den_box_open α β).measurableSet.diff hK.measurableSet
  have hbd : ∀ᵐ x ∂m, |g x - f x| ≤ ‖g x - u x‖ + (box α β \ K).indicator (fun _ => M) x +
      δ / (3 * (m.real univ + 1)) := hae.mono fun x hx => by
    have h1 : |g x - v x| ≤ |g x - u x| := by
      have h0 := abs_le.1 (hb x hx)
      have h2 : max (min (g x) M) (-M) = g x := by rw [min_eq_left h0.2, max_eq_left h0.1]
      have h3 := abs_min_sub_min_le_max (g x) M (u x) M
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h3
      have h4 := (abs_max_sub_max_le_abs (min (g x) M) (min (u x) M) (-M)).trans h3
      rwa [h2] at h4
    have h2 : |v x - χ x * v x| ≤ (box α β \ K).indicator (fun _ => M) x := by
      by_cases hxK : x ∈ K
      · simp [hxK, hχ1 hxK]
      · rw [indicator_of_mem (show x ∈ box α β \ K from ⟨hx, hxK⟩), ← one_sub_mul, abs_mul,
          abs_of_nonneg (sub_nonneg.2 (hχ x).2)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hχ x).1])).trans (hv x)
    have h3 := (hfh x hx).trans (min_le_right _ _)
    rw [abs_sub_comm] at h3
    calc |g x - f x| = |(g x - v x) + (v x - χ x * v x) + (χ x * v x - f x)| := by ring_nf
      _ ≤ _ := (abs_add_three _ _ _).trans (add_le_add_three h1 h2 h3)
  have hi1 : Integrable ((box α β \ K).indicator fun _ => M) m :=
    (integrable_const M).indicator hKc
  have hi2 : Integrable (fun x => ‖g x - u x‖) m := (hgi.sub hui).norm
  have hi3 : Integrable (fun x => ‖g x - u x‖ + (box α β \ K).indicator (fun _ => M) x) m :=
    hi2.add hi1
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (hi3.add (integrable_const _)) hbd).trans ?_
  have e1 : m.real (box α β \ K) * M ≤ δ / 3 := by
    have h1 : m.real (box α β \ K) ≤ δ / (3 * (M + 1)) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hKm.le
    calc _ ≤ δ / (3 * (M + 1)) * (M + 1) := by gcongr; linarith
      _ = _ := by field_simp
  have e2 : m.real univ * (δ / (3 * (m.real univ + 1))) ≤ δ / 3 := by
    calc _ ≤ (m.real univ + 1) * (δ / (3 * (m.real univ + 1))) := by gcongr; linarith
      _ = _ := by field_simp
  simp only [Pi.add_apply]
  rw [integral_add hi3 (integrable_const _), integral_add hi2 hi1,
    integral_indicator_const _ hKc, integral_const, smul_eq_mul, smul_eq_mul]
  linarith

private theorem tv_ext {α β : E d} (hαβ : ∀ i, α i < β i) {m m' : Measure (E d)} [IsFiniteMeasure m]
    [IsFiniteMeasure m'] (hm : m (box α β)ᶜ = 0) (hm' : m' (box α β)ᶜ = 0) {η : ℝ}
    (h : ∀ f ∈ SS α β, (∀ x ∈ box α β, |f x| ≤ 1) → |(∫ x, f x ∂m) - ∫ x, f x ∂m'| ≤ η)
    {g : E d → ℝ} (hg : Measurable g) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x ∈ box α β, |g x| ≤ M) :
    |(∫ x, g x ∂m) - ∫ x, g x ∂m'| ≤ η * M := by
  have key : ∀ δ : ℝ, 0 < δ → |(∫ x, g x ∂m) - ∫ x, g x ∂m'| ≤ η * (M + δ) + δ := fun δ hδ => by
    obtain ⟨f, hf, hfb, hfi⟩ := den_approx hαβ (m := m + m') (by simp [hm, hm']) hg hM hb hδ
    have hfm := (SS_contDiff hf).continuous.measurable
    have i1 := den_integrable hm hg hb
    have i2 := den_integrable hm' hg hb
    have j1 := den_integrable hm hfm hfb
    have j2 := den_integrable hm' hfm hfb
    have hp : 0 < M + δ := by positivity
    have h1 := h ((M + δ)⁻¹ • f) ((SS α β).smul_mem _ hf) fun x hx => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hp)]
      exact (inv_mul_le_one₀ hp).2 (hfb x hx)
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul] at h1
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hp), inv_mul_le_iff₀ hp] at h1
    rw [integral_add_measure (f := fun x => |g x - f x|) (i1.sub j1).abs (i2.sub j2).abs] at hfi
    have h2 := abs_integral_le_integral_abs (f := fun x => g x - f x) (μ := m)
    have h3 := abs_integral_le_integral_abs (f := fun x => g x - f x) (μ := m')
    rw [integral_sub i1 j1] at h2
    rw [integral_sub i2 j2] at h3
    rw [abs_le] at *
    constructor <;> linarith
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (b := 𝓝[>] (0 : ℝ))
    (g := fun δ => η * (M + δ) + δ) ?_ (eventually_mem_nhdsWithin.mono key)
  have : Continuous fun δ : ℝ => η * (M + δ) + δ := by fun_prop
  simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds

end

section

variable {d : ℕ}

private theorem mil_drift {c : E d → E d} (hc : ContDiffOn ℝ 1 c (orthant d)) {α β : E d}
    (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      ∀ f ∈ SS α β, (∀ x ∈ box α β, |f x| ≤ 1) →
        ∀ x ∈ box α β, |mil_dr c (heat t f) x| ≤ C * (√t)⁻¹ := by
  choose M hM0 hM using fun i => mil_bdd (β := β) hα
    ((continuous_apply i).comp_continuousOn hc.continuousOn)
  refine ⟨∑ i, M i + 1, by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hM0 i; linarith,
    fun t ht f hf h1 x hx => ?_⟩
  have h2 : 0 ≤ (√t)⁻¹ := by positivity
  calc |mil_dr c (heat t f) x| ≤ ∑ i, |c x i * pd i (heat t f) x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, M i * (√t)⁻¹ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (hM i x hx) (by simpa using heat_grad hαβ hf ht h1 i x)
          (abs_nonneg _) (hM0 i)
    _ ≤ _ := by rw [← Finset.sum_mul]; linarith

private theorem mil_sqrt {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun r => (√(T - r))⁻¹) volume 0 T ∧
      ∫ r in (0 : ℝ)..T, (√(T - r))⁻¹ = 2 * √T := by
  have h1 : EqOn (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) (fun x => (√x)⁻¹) (uIcc 0 T) := by
    intro x hx
    rw [uIcc_of_le hT] at hx
    simp only [Real.sqrt_eq_rpow, Real.rpow_neg hx.1]
  have h2 : IntervalIntegrable (fun x : ℝ => (√x)⁻¹) volume 0 T :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).congr (h1.mono uIoc_subset_uIcc)
  constructor
  · simpa using (h2.comp_sub_left T).symm
  · rw [intervalIntegral.integral_comp_sub_left (fun x => (√x)⁻¹), sub_self, sub_zero,
      ← intervalIntegral.integral_congr h1, integral_rpow (Or.inl (by norm_num)),
      Real.sqrt_eq_rpow]
    norm_num
    ring

/-- Uniqueness on a short time interval whose length depends on the drift and the box only. -/
private theorem mil_loc {c : E d → E d} (hc : ContDiffOn ℝ 1 c (orthant d)) {α β : E d}
    (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i) {B : ℝ≥0} :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ m m' : ℝ → Measure (E d), Measurable m → Measurable m' →
      (∀ t, m t univ ≤ B) → (∀ t, m' t univ ≤ B) → (∀ t, m t (box α β)ᶜ = 0) →
      (∀ t, m' t (box α β)ᶜ = 0) → (∀ f ∈ SS α β, ∀ t ∈ Icc 0 T₀, mil_D m m' t f =
        mil_D m m' 0 f + ∫ r in (0 : ℝ)..t, (mil_D m m' r (LL c f) + 0)) →
      m 0 = m' 0 → ∀ t ∈ Icc 0 T₀, m t = m' t := by
  obtain ⟨C, hC, hdr⟩ := mil_drift hc hα hαβ
  refine ⟨(1 / (4 * C)) ^ 2, by positivity, fun m m' hm hm' hB hB' hs hs' heq h0 => ?_⟩
  have hf1 : ∀ t, IsFiniteMeasure (m t) := fun t => ⟨(hB t).trans_lt ENNReal.coe_lt_top⟩
  have hf2 : ∀ t, IsFiniteMeasure (m' t) := fun t => ⟨(hB' t).trans_lt ENNReal.coe_lt_top⟩
  have key : ∀ k : ℕ, ∀ t ∈ Icc 0 ((1 / (4 * C)) ^ 2), ∀ g : E d → ℝ, Measurable g →
      ∀ M : ℝ, 0 ≤ M → (∀ x ∈ box α β, |g x| ≤ M) →
        |mil_D m m' t g| ≤ 2 * B * (1 / 2) ^ k * M := by
    intro k
    induction k with
    | zero =>
      intro t _ g _ M hM0 hM
      simpa using mil_D_le hB hB' hs hs' hM0 hM t
    | succ k ih =>
      intro t ht g hg M hM0 hM
      refine tv_ext hαβ (hs t) (hs' t) (fun f hf h1 => ?_) hg hM0 hM
      have h2 := mild hc hα hαβ hm hm' hB hB' hs hs' (src := fun _ _ => 0) (by simp)
        (fun _ _ => continuous_const) heq t ht f hf
      rw [h2, h0, sub_self, zero_add, ← Real.norm_eq_abs]
      set S : ℝ := 2 * B * (1 / 2) ^ k with hS
      have hS0 : 0 ≤ S := by positivity
      obtain ⟨h3, h4⟩ := mil_sqrt ht.1
      refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun r => S * C * (√(t - r))⁻¹)
        ht.1 ?_ (h3.const_mul _)).trans ?_
      · filter_upwards [compl_mem_ae_iff.2 (measure_singleton t)] with r hr hrt
        have h5 : 0 < t - r := sub_pos.2 (lt_of_le_of_ne hrt.2 hr)
        have h6 := hdr _ h5 f hf h1
        have h7 := ih r ⟨hrt.1.le, hrt.2.trans ht.2⟩ _ (mil_indm (β := β) hα
          (mil_dr_cont hc (SS_contDiff (heat_mem hf h5.le)))) (C * (√(t - r))⁻¹)
          (by positivity) fun x hx => by rw [indicator_of_mem hx]; exact h6 x hx
        rw [mil_D, integral_congr_ae (mil_ind (hs r) _),
          integral_congr_ae (mil_ind (hs' r) _)] at h7
        rw [add_zero, mul_assoc]
        exact h7
      · rw [intervalIntegral.integral_const_mul, h4]
        have h8 : √t ≤ 1 / (4 * C) := Real.sqrt_le_iff.2 ⟨by positivity, ht.2⟩
        have h9 : C * √t ≤ 1 / 4 :=
          (mul_le_mul_of_nonneg_left h8 hC.le).trans_eq (by field_simp)
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left h9 hS0]
  intro t ht
  refine Measure.ext fun A hA => ?_
  have h1 : ∀ k : ℕ, |mil_D m m' t (A.indicator 1)| ≤ 2 * B * (1 / 2) ^ k * 1 := fun k =>
    key k t ht _ (measurable_one.indicator hA) 1 zero_le_one fun x _ => by
      by_cases hx : x ∈ A <;> simp [hx]
  have h2 : Tendsto (fun k : ℕ => 2 * (B : ℝ) * (1 / 2) ^ k * 1) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (2 * (B : ℝ))
  have h3 := abs_nonpos_iff.1 (ge_of_tendsto' h2 h1)
  rw [mil_D, integral_indicator_one hA, integral_indicator_one hA, sub_eq_zero] at h3
  exact (measureReal_eq_measureReal_iff).1 h3

private theorem fwd_unique {c : E d → E d} (hc : ContDiffOn ℝ 1 c (orthant d)) {α β : E d}
    (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i) {m m' : ℝ → Measure (E d)}
    (hm : Measurable m) (hm' : Measurable m') {B : ℝ≥0} (hB : ∀ t, m t univ ≤ B)
    (hB' : ∀ t, m' t univ ≤ B) (hs : ∀ t, m t (box α β)ᶜ = 0) (hs' : ∀ t, m' t (box α β)ᶜ = 0)
    (heq : ∀ f ∈ SS α β, ∀ s t, 0 ≤ s → s ≤ t →
      ∫ y, f y ∂m t = (∫ y, f y ∂m s) + ∫ r in s..t, ∫ y, LL c f y ∂m r)
    (heq' : ∀ f ∈ SS α β, ∀ s t, 0 ≤ s → s ≤ t →
      ∫ y, f y ∂m' t = (∫ y, f y ∂m' s) + ∫ r in s..t, ∫ y, LL c f y ∂m' r)
    (h0 : m 0 = m' 0) : ∀ t, 0 ≤ t → m t = m' t := by
  obtain ⟨T₀, hT, hloc⟩ := mil_loc hc hα hαβ (B := B)
  have key : ∀ n : ℕ, ∀ t ∈ Icc 0 (n * T₀), m t = m' t := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      rwa [this]
    | succ n ih =>
      intro t ht
      rcases le_total t (n * T₀) with h | h
      · exact ih t ⟨ht.1, h⟩
      have hn : 0 ≤ n * T₀ := by positivity
      have h1 := hloc (fun r => m (n * T₀ + r)) (fun r => m' (n * T₀ + r))
        (hm.comp (measurable_const_add _)) (hm'.comp (measurable_const_add _))
        (fun _ => hB _) (fun _ => hB' _) (fun _ => hs _) (fun _ => hs' _) ?_
        (by simpa using ih _ ⟨hn, le_rfl⟩) (t - n * T₀)
        ⟨sub_nonneg.2 h, by have := ht.2; push_cast at this; linarith⟩
      · simpa using h1
      intro f hf r hr
      have hL : ContinuousOn (LL c f) (orthant d) := continuousOn_finsetSum _ fun i _ =>
        ((mil_pd_smooth (mil_pd_smooth (SS_contDiff hf) i) i).continuous.continuousOn.div_const
          _).add (((continuous_apply i).comp_continuousOn hc.continuousOn).mul
            (mil_pd_smooth (SS_contDiff hf) i).continuous.continuousOn)
      have hr' : n * T₀ ≤ n * T₀ + r := le_add_of_nonneg_right hr.1
      have h2 : ∀ {μ : ℝ → Measure (E d)}, Measurable μ → (∀ t, μ t univ ≤ B) →
          (∀ t, μ t (box α β)ᶜ = 0) → IntervalIntegrable (fun r => ∫ y, LL c f y ∂μ r)
            volume (n * T₀) (n * T₀ + r) := fun {μ} h3 h4 h5 => by
        simpa [mil_D] using mil_D_int (m' := fun _ => 0) hα h3 measurable_const h4 (by simp) h5
          (by simp) hL (n * T₀) (n * T₀ + r)
      have h3 := intervalIntegral.integral_comp_add_left (a := 0) (b := r)
        (fun r => mil_D m m' r (LL c f)) (n * T₀)
      simp only [add_zero, mil_D] at h3 ⊢
      rw [h3, intervalIntegral.integral_sub (h2 hm hB hs) (h2 hm' hB' hs'),
        heq f hf _ _ hn hr', heq' f hf _ _ hn hr']
      ring
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_ge (t / T₀)
  exact key n t ⟨ht, (div_le_iff₀ hT).1 hn⟩

end

section

/-! Forward equation as an equality, and the semigroup property. -/

variable {d : ℕ}

private theorem ker_LL_neg (c : E d → E d) (f : E d → ℝ) (x : E d) :
    LL c (fun y => -f y) x = -LL c f x := by
  have h (i : Fin d) (g : E d → ℝ) : pd i (fun y => -g y) = fun y => -pd i g y := by
    funext y; simp [pd, fderiv_fun_neg]
  simp only [LL, h, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem ker_box_meas (α β : E d) : MeasurableSet (box α β) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

private theorem ker_box_open (α β : E d) : IsOpen (box α β) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

private theorem ker_closure {α β : E d} (hα : ∀ i, 0 < α i) : Icc α β ⊆ orthant d :=
  fun _ hx i => (hα i).trans_le (hx.1 i)

private theorem ker_box_sub (α β : E d) : box α β ⊆ Icc α β :=
  fun _ hx => ⟨fun i => (hx i (mem_univ i)).1.le, fun i => (hx i (mem_univ i)).2.le⟩

private theorem ker_pd_cont {n : ℕ} {f : E d → ℝ} {s : Set (E d)} (hs : IsOpen s)
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f s) (i : Fin d) : ContDiffOn ℝ n (pd i f) s :=
  ((hf.fderiv_of_isOpen hs (by norm_cast)).clm_apply contDiffOn_const)

private theorem ker_orthant_open : IsOpen (orthant d) := by
  have : orthant d = Set.pi univ fun _ => Ioi 0 := by ext; simp [orthant]
  exact this ▸ isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi

private theorem ker_LL_cont {c : E d → E d} (hc : ContDiffOn ℝ 1 c (orthant d)) {f : E d → ℝ}
    (hf : ContDiffOn ℝ 2 f (orthant d)) : ContinuousOn (LL c f) (orthant d) := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  have h1 := ker_pd_cont (n := 1) ker_orthant_open hf i
  have h2 := ker_pd_cont (n := 0) ker_orthant_open h1 i
  exact (h2.continuousOn.div_const _).add
    (((continuous_apply i).comp_continuousOn hc.continuousOn).mul h1.continuousOn)

/-- On a box the generator image agrees with a bounded measurable function. -/
private theorem ker_LL_ind {c : E d → E d} (hc : ContDiffOn ℝ 1 c (orthant d)) {α β : E d}
    (hα : ∀ i, 0 < α i) {f : E d → ℝ} (hf : ContDiffOn ℝ 2 f (orthant d)) :
    ∃ (F : E d → ℝ) (M : ℝ), Measurable F ∧ (∀ x, |F x| ≤ M) ∧ ∀ m : Measure (E d),
      m (box α β)ᶜ = 0 → ∫ y, LL c f y ∂m = ∫ y, F y ∂m := by
  have h1 := (ker_LL_cont hc hf).mono (ker_closure (β := β) hα)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h1
  refine ⟨(box α β).indicator (LL c f), max M 0, ?_, fun x => ?_, fun m hm => ?_⟩
  · refine measurable_of_isOpen fun U hU => ?_
    classical
    obtain ⟨V, hV, h⟩ := continuousOn_iff'.1 (h1.mono (ker_box_sub α β)) U hU
    rw [Set.indicator_preimage, Set.ite, h]
    exact (hV.measurableSet.inter (ker_box_meas α β)).union
      ((measurable_const hU.measurableSet).diff (ker_box_meas α β))
  · by_cases hx : x ∈ box α β
    · rw [indicator_of_mem hx]
      exact (hM x (ker_box_sub α β hx)).trans (le_max_left _ _)
    · simp [indicator_of_notMem hx]
  · refine integral_congr_ae ?_
    filter_upwards [show ∀ᵐ y ∂m, y ∈ box α β from hm] with y hy
    rw [indicator_of_mem hy]

private theorem ker_int_bind {μ : Measure (E d)} [IsFiniteMeasure μ] {κ : E d → Measure (E d)}
    (hκ : Measurable κ) (h1 : ∀ y, κ y univ ≤ 1) {f : E d → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) : ∫ y, f y ∂μ.bind κ = ∫ y, ∫ z, f z ∂κ y ∂μ := by
  let K : ProbabilityTheory.Kernel (E d) (E d) := ⟨κ, hκ⟩
  have : ProbabilityTheory.IsFiniteKernel K := ⟨1, ENNReal.one_lt_top, h1⟩
  have h2 := ProbabilityTheory.Kernel.integral_comp (η := K)
    (κ := ProbabilityTheory.Kernel.const Unit μ) (a := ()) (f := f)
    (Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall hM))
  rwa [ProbabilityTheory.Kernel.comp_apply] at h2

private theorem ker_SS2 {α β : E d} {f : E d → ℝ} (hf : f ∈ SS α β) {n : ℕ} : ContDiff ℝ n f :=
  (SS_contDiff hf).of_le (by exact_mod_cast le_top)

private theorem ker_SS_bdd {α β : E d} (hαβ : ∀ i, α i < β i) {f : E d → ℝ} (hf : f ∈ SS α β) :
    ∃ M : ℝ, ∀ x, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := α) (b := β)).exists_bound_of_continuousOn
    (SS_contDiff hf).continuous.continuousOn
  exact ⟨M, SS_bound hαβ hf fun x hx => hM x (ker_box_sub α β hx)⟩

section KDsec

variable {c : E d → E d} {p : ℝ → E d → Measure (E d)}
  {q : E d → E d → ℝ → E d → Measure (E d)}

private theorem ker_q_one (K : KD d c p q) {α β : E d} (hα : ∀ i, 0 < α i) (t : ℝ) (x : E d) :
    q α β t x univ ≤ 1 := (K.q_le α β hα t x univ).trans (K.p_le t x)

private theorem q_fwd_eq (K : KD d c p q) {α β : E d} (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i)
    {f : E d → ℝ} (hf : ContDiffOn ℝ 2 f (orthant d)) (h0 : ∀ y ∈ frontier (box α β), f y = 0)
    (x : E d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ y, f y ∂q α β t x = (∫ y, f y ∂q α β s x) + ∫ r in s..t, ∫ y, LL c f y ∂q α β r x := by
  have _ := hαβ
  by_cases hx : x ∈ box α β
  · refine le_antisymm (K.q_fwd α β hα x hx f hf (fun y hy => (h0 y hy).ge) s t hs hst) ?_
    have h := K.q_fwd α β hα x hx (fun y => -f y) hf.neg
      (fun y hy => by simp [h0 y hy]) s t hs hst
    simp only [ker_LL_neg, integral_neg, intervalIntegral.integral_neg] at h
    linarith
  · simp [K.q_out α β _ x hx]

/-- Chapman-Kolmogorov in integrated form. -/
private theorem ker_bind (K : KD d c p q) {α β : E d} (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : E d) :
    q α β (s + t) x = (q α β s x).bind (q α β t) := by
  have hq (r : ℝ) : Measurable (q α β r) := (K.q_meas α β).comp measurable_prodMk_left
  have hfin (r : ℝ) (y : E d) : IsFiniteMeasure (q α β r y) :=
    ⟨(ker_q_one K hα r y).trans_lt ENNReal.one_lt_top⟩
  by_cases hx : x ∈ box α β
  swap
  · simp [K.q_out α β _ x hx]
  refine fwd_unique (m := fun r => q α β (s + r) x) (m' := fun r => (q α β s x).bind (q α β r))
    K.c_smooth hα hαβ (B := 1) ?_ ?_ (fun r => ker_q_one K hα _ x) (fun r => ?_)
    (fun r => K.q_supp α β _ x) (fun r => ?_) (fun f hf a b ha hab => ?_)
    (fun f hf a b ha hab => ?_) ?_ t ht
  · exact (K.q_meas α β).comp ((measurable_const_add s).prodMk measurable_const)
  · refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.bind_apply hA (hq _).aemeasurable]
    exact ((Measure.measurable_coe hA).comp (K.q_meas α β)).lintegral_prod_right'
  · rw [Measure.bind_apply MeasurableSet.univ (hq _).aemeasurable]
    exact (lintegral_mono fun y => ker_q_one K hα r y).trans
      (by simpa using ker_q_one K hα s x)
  · rw [Measure.bind_apply (ker_box_meas α β).compl (hq _).aemeasurable]
    simp [K.q_supp α β]
  · have h1 := q_fwd_eq K hα hαβ (ker_SS2 hf).contDiffOn
      (fun y hy => SS_zero hαβ hf hy) x (s := s + a) (t := s + b) (by linarith) (by linarith)
    rw [h1, ← intervalIntegral.integral_comp_add_left
      (fun r => ∫ y, LL c f y ∂q α β r x) s]
  · have hf2 : ContDiffOn ℝ 2 f (orthant d) := (ker_SS2 hf).contDiffOn
    obtain ⟨F, M, hF, hM, hFe⟩ := ker_LL_ind K.c_smooth (β := β) hα hf2
    obtain ⟨M', hM'⟩ := ker_SS_bdd hαβ hf
    have hfm := (SS_contDiff hf).continuous.measurable
    have hb (r : ℝ) (g : E d → ℝ) (L : ℝ) (hL : ∀ x, |g x| ≤ L) (y : E d) :
        ‖∫ z, g z ∂q α β r y‖ ≤ L :=
      (norm_integral_le_of_norm_le_const (Eventually.of_forall hL)).trans
        (mul_le_of_le_one_right ((abs_nonneg _).trans (hL 0))
          (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ker_q_one K hα r y)))
    let κ : ProbabilityTheory.Kernel (ℝ × E d) (E d) := ⟨_, K.q_meas α β⟩
    have : ProbabilityTheory.IsFiniteKernel κ :=
      ⟨1, ENNReal.one_lt_top, fun z => ker_q_one K hα z.1 z.2⟩
    have hG (g : E d → ℝ) (hg : Measurable g) :
        StronglyMeasurable fun z : ℝ × E d => ∫ y, g y ∂q α β z.1 z.2 :=
      (hg.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
        (f := fun z => g z.2)
    have hi (r : ℝ) : Integrable (fun y => ∫ z, f z ∂q α β r y) (q α β s x) :=
      Integrable.of_bound ((hG f hfm).comp_measurable measurable_prodMk_left).aestronglyMeasurable
        M' (Eventually.of_forall (hb r f M' hM'))
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.uIoc a b)) :=
      ⟨by simp [Set.uIoc]⟩
    have hi2 : Integrable (Function.uncurry fun (r : ℝ) (y : E d) => ∫ z, F z ∂q α β r y)
        ((volume.restrict (Set.uIoc a b)).prod (q α β s x)) :=
      Integrable.of_bound (hG F hF).aestronglyMeasurable M
        (Eventually.of_forall fun z => hb z.1 F M hM z.2)
    have h3 (r : ℝ) : ∫ y, LL c f y ∂(q α β s x).bind (q α β r) =
        ∫ y, ∫ z, F z ∂q α β r y ∂q α β s x := by
      rw [← ker_int_bind (hq r) (ker_q_one K hα r) hF hM]
      refine hFe _ ?_
      rw [Measure.bind_apply (ker_box_meas α β).compl (hq _).aemeasurable]
      simp [K.q_supp α β]
    simp only [h3, ker_int_bind (hq _) (ker_q_one K hα _) hfm hM']
    rw [intervalIntegral_integral_swap hi2, ← integral_add (hi a) ?_]
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [← hFe _ (K.q_supp α β _ y)]
      exact q_fwd_eq K hα hαβ hf2 (fun y hy => SS_zero hαβ hf hy) y ha hab
    · simp only [intervalIntegral.integral_of_le hab]
      rw [uIoc_of_le hab] at hi2
      exact hi2.integral_prod_right
  · simp only [add_zero]
    refine Eq.trans Measure.bind_dirac.symm (Measure.bind_congr_right ?_)
    filter_upwards [show ∀ᵐ y ∂q α β s x, y ∈ box α β from K.q_supp α β s x] with y hy
    exact (K.q_zero α β hα y hy).symm

private theorem q_semi (K : KD d c p q) {α β : E d} (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : E d) {A : Set (E d)} (hA : MeasurableSet A) :
    q α β (s + t) x A = ∫⁻ y, q α β t y A ∂q α β s x := by
  have h : Measurable (q α β t) := (K.q_meas α β).comp measurable_prodMk_left
  rw [ker_bind K hα hαβ hs ht, Measure.bind_apply hA h.aemeasurable]

private theorem p_semi (K : KD d c p q) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {x : E d}
    (hx : x ∈ orthant d) {A : Set (E d)} (hA : MeasurableSet A) :
    p (s + t) x A = ∫⁻ y, p t y A ∂p s x := by
  have hlo (n : ℕ) : ∀ i, 0 < lo d n i := fun i => by simp [lo]
  have hle (n : ℕ) := K.q_le (lo d n) (hi d n) (hlo n)
  have hpm : Measurable fun y => p t y A :=
    (Measure.measurable_coe hA).comp (K.p_meas.comp measurable_prodMk_left)
  have hqm (n : ℕ) : Measurable fun y => q (lo d n) (hi d n) t y A :=
    (Measure.measurable_coe hA).comp ((K.q_meas _ _).comp measurable_prodMk_left)
  have hp1 (r : ℝ) (y : E d) (B : Set (E d)) : p r y B ≤ 1 :=
    (measure_mono (subset_univ _)).trans (K.p_le r y)
  have hfin (n : ℕ) : IsFiniteMeasure (q (lo d n) (hi d n) s x) :=
    ⟨(ker_q_one K (hlo n) s x).trans_lt ENNReal.one_lt_top⟩
  have hsemi : ∀ᶠ n : ℕ in atTop, q (lo d n) (hi d n) (s + t) x A =
      ∫⁻ y, q (lo d n) (hi d n) t y A ∂q (lo d n) (hi d n) s x := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine q_semi K (hlo n) (fun i => ?_) hs ht x hA
    exact (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)).trans
      (one_lt_pow₀ one_lt_two (by omega))
  refine le_antisymm (le_of_tendsto (K.q_exh _ x hx A hA) (hsemi.mono fun n hn => ?_)) ?_
  · exact hn ▸ lintegral_mono' (hle n s x) fun y => hle n t y A
  have h1 : Tendsto (fun n : ℕ => ∫⁻ y, (p t y A - q (lo d n) (hi d n) t y A) ∂p s x) atTop
      (𝓝 0) := by
    rw [← lintegral_zero (μ := p s x)]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun n => hpm.sub (hqm n)) (fun n => Eventually.of_forall fun y =>
        tsub_le_self.trans (hp1 t y A)) ?_ ?_
    · simpa using ((hp1 s x univ).trans_lt ENNReal.one_lt_top).ne
    · filter_upwards [show ∀ᵐ y ∂p s x, y ∈ orthant d from K.p_supp s x] with y hy
      have h2 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := p t y A)) (K.q_exh t y hy A hA)
        (Or.inl ((hp1 t y A).trans_lt ENNReal.one_lt_top).ne)
      simpa using h2
  have h2 : Tendsto (fun n : ℕ => p s x univ - q (lo d n) (hi d n) s x univ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := p s x univ))
      (K.q_exh s x hx univ MeasurableSet.univ)
      (Or.inl ((hp1 s x univ).trans_lt ENNReal.one_lt_top).ne)
  have h3 := ((K.q_exh (s + t) x hx A hA).add h1).add h2
  simp only [add_zero] at h3
  refine ge_of_tendsto h3 (hsemi.mono fun n hn => ?_)
  have h4 : ∫⁻ y, p t y A ∂p s x ≤ (∫⁻ y, p t y A ∂q (lo d n) (hi d n) s x) +
      (p s x univ - q (lo d n) (hi d n) s x univ) := by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le (hle n s x)]
    rw [lintegral_add_measure, add_comm, ← Measure.sub_apply MeasurableSet.univ (hle n s x)]
    gcongr
    exact (lintegral_mono fun y => hp1 t y A).trans (by simp)
  refine h4.trans (add_le_add_left ?_ _)
  rw [hn]
  calc ∫⁻ y, p t y A ∂q (lo d n) (hi d n) s x
      = ∫⁻ y, (q (lo d n) (hi d n) t y A + (p t y A - q (lo d n) (hi d n) t y A))
          ∂q (lo d n) (hi d n) s x :=
        lintegral_congr fun y => (add_tsub_cancel_of_le (hle n t y A)).symm
    _ ≤ _ := by
      rw [lintegral_add_left (hqm n)]
      gcongr
      exact hle n s x

end KDsec

end

section

/-! Short time comparison with the heat operator, and Lipschitz dependence on the start. -/

variable {d : ℕ}

section KDsec

variable {c : E d → E d} {p : ℝ → E d → Measure (E d)}
  {q : E d → E d → ℝ → E d → Measure (E d)}

private theorem ker_int_le {m : Measure (E d)} (hm : m univ ≤ 1) {α β : E d}
    (hs : m (box α β)ᶜ = 0) {f : E d → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ y ∈ box α β, |f y| ≤ L) : |∫ y, f y ∂m| ≤ L := by
  have : IsFiniteMeasure m := ⟨hm.trans_lt ENNReal.one_lt_top⟩
  refine (norm_integral_le_of_norm_le_const (f := f) (C := L) ?_).trans
    (mul_le_of_le_one_right hL0 (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hm)))
  filter_upwards [show ∀ᵐ y ∂m, y ∈ box α β from hs] with y hy using hL y hy

private theorem ker_sqrt_int {s : ℝ} (hs : 0 ≤ s) (A : ℝ) :
    IntervalIntegrable (fun r => A / √(s - r)) volume 0 s ∧
      ∫ r in (0 : ℝ)..s, A / √(s - r) = 2 * A * √s := by
  have h1 : ∀ r ∈ uIoc 0 s, A * (s - r) ^ (-(1 / 2) : ℝ) = A / √(s - r) := fun r hr => by
    rw [uIoc_of_le hs] at hr
    rw [Real.rpow_neg (by linarith [hr.2]), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have h2 : IntervalIntegrable (fun r : ℝ => A * (s - r) ^ (-(1 / 2) : ℝ)) volume 0 s := by
    simpa using (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left s).symm).const_mul A
  refine ⟨h2.congr h1, ?_⟩
  rw [← intervalIntegral.integral_congr_ae (Eventually.of_forall h1),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun r : ℝ => r ^ (-(1 / 2) : ℝ)) s,
    integral_rpow (Or.inl (by norm_num)), Real.sqrt_eq_rpow]
  norm_num
  ring

private theorem q_short (K : KD d c p q) {α β : E d} (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ box α β, ∀ f ∈ SS α β, ∀ M : ℝ,
      (∀ y ∈ box α β, |f y| ≤ M) →
        |(∫ y, f y ∂q α β s x) - heat s f x| ≤ C * √s * M := by
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (K.c_smooth.continuousOn.mono (ker_closure (β := β) hα))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD α ⟨le_rfl, fun i => (hαβ i).le⟩)
  refine ⟨2 * (d * D) + 1, by positivity, fun s hs x hx f hf M hM => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
  have h1 := mild K.c_smooth hα hαβ (m := fun r => q α β r x) (m' := fun _ => 0) (B := 1)
    ((K.q_meas α β).comp (measurable_id.prodMk measurable_const)) measurable_const
    (fun t => ker_q_one K hα t x) (by simp) (fun t => K.q_supp α β t x) (by simp)
    (src := fun _ _ => 0) (by simp) (fun _ _ => continuous_const) (T₀ := 1)
    (fun g hg t ht => by
      simpa using q_fwd_eq K hα hαβ (ker_SS2 hg).contDiffOn
        (fun y hy => SS_zero hαβ hg hy) x le_rfl ht.1) s hs f hf
  simp only [integral_zero_measure, sub_zero, add_zero, K.q_zero α β hα x hx,
    integral_dirac] at h1
  rw [h1, add_sub_cancel_left]
  obtain ⟨hi, hv⟩ := ker_sqrt_int hs.1 (d * D * M)
  have h2 := intervalIntegral.norm_integral_le_of_norm_le hs.1
    (f := fun r => ∫ y, ∑ i, c y i * pd i (heat (s - r) f) y ∂q α β r x) ?_ hi
  · rw [hv] at h2
    refine h2.trans ?_
    nlinarith [mul_nonneg (Real.sqrt_nonneg s) hM0]
  · filter_upwards [compl_mem_ae_iff.2 (measure_singleton s)] with r hr hr'
    have hr2 : 0 < s - r := sub_pos.2 (lt_of_le_of_ne hr'.2 hr)
    refine ker_int_le (ker_q_one K hα r x) (K.q_supp α β r x) (by positivity) fun y hy => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (D * (M / √(s - r))) fun i _ => ?_).trans
      (le_of_eq (by simp; ring))
    rw [abs_mul]
    exact mul_le_mul ((norm_le_pi_norm (c y) i).trans (hD y (ker_box_sub α β hy)))
      (heat_grad hαβ hf hr2 hM i y) (abs_nonneg _) hD0

private theorem ker_heat_lip {α β : E d} (hαβ : ∀ i, α i < β i) {f : E d → ℝ} (hf : f ∈ SS α β)
    {s : ℝ} (hs : 0 < s) (hM : ∀ x ∈ box α β, |f x| ≤ 1) (x x' : E d) :
    |heat s f x - heat s f x'| ≤ d / √s * ‖x - x'‖ := by
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun y _ =>
    ((SS_contDiff (heat_mem hf hs.le)).differentiable (by simp)) y) (fun y _ => ?_)
    (mem_univ x') (mem_univ x)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h1 : fderiv ℝ (heat s f) y v = ∑ i, v i * pd i (heat s f) y := by
    conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (‖v‖ * (1 / √s)) fun i _ => ?_).trans
      (le_of_eq (by simp; ring)))
  rw [abs_mul]
  exact mul_le_mul (norm_le_pi_norm v i) (heat_grad hαβ hf hs hM i y) (abs_nonneg _)
    (norm_nonneg v)

private theorem q_lip (K : KD d c p q) {α β : E d} (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t, s ≤ t → ∀ x ∈ box α β, ∀ x' ∈ box α β,
      ∀ h : E d → ℝ, Measurable h → (∀ y, |h y| ≤ 1) →
        |(∫ y, h y ∂q α β t x) - ∫ y, h y ∂q α β t x'| ≤ C * (√s + ‖x - x'‖ / √s) := by
  obtain ⟨C, hC, hq⟩ := q_short K hα hαβ
  refine ⟨2 * C + d, by positivity, fun s hs t hst x hx x' hx' h hh h1 => ?_⟩
  have hfin (y : E d) : IsFiniteMeasure (q α β s y) :=
    ⟨(ker_q_one K hα s y).trans_lt ENNReal.one_lt_top⟩
  have hm : Measurable (q α β (t - s)) := (K.q_meas α β).comp measurable_prodMk_left
  have hb (y : E d) : ∫ z, h z ∂q α β t y = ∫ y', ∫ z, h z ∂q α β (t - s) y' ∂q α β s y := by
    rw [← ker_int_bind hm (ker_q_one K hα _) hh h1, ← ker_bind K hα hαβ hs.1.le
      (sub_nonneg.2 hst), add_sub_cancel]
  let κ : ProbabilityTheory.Kernel (E d) (E d) := ⟨_, hm⟩
  have : ProbabilityTheory.IsFiniteKernel κ :=
    ⟨1, ENNReal.one_lt_top, ker_q_one K hα (t - s)⟩
  have hg : Measurable fun y => ∫ z, h z ∂q α β (t - s) y :=
    ((hh.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
      (f := fun z => h z.2)).measurable
  rw [hb, hb, ← mul_one ((2 * C + d) * _)]
  refine tv_ext hαβ (K.q_supp α β s x) (K.q_supp α β s x') (fun f hf hf1 => ?_) hg zero_le_one
    fun y _ => ker_int_le (ker_q_one K hα _ y) (K.q_supp α β _ y) zero_le_one fun z _ => h1 z
  have h2 := hq s ⟨hs.1.le, hs.2⟩ x hx f hf 1 hf1
  have h3 := hq s ⟨hs.1.le, hs.2⟩ x' hx' f hf 1 hf1
  have h4 := ker_heat_lip hαβ hf hs.1 hf1 x x'
  have h5 : 0 ≤ C * (‖x - x'‖ / √s) := by positivity
  have h6 : 0 ≤ (d : ℝ) * √s := by positivity
  have h7 : (2 * C + d) * (√s + ‖x - x'‖ / √s) = 2 * (C * √s * 1) + d * √s +
    2 * (C * (‖x - x'‖ / √s)) + d / √s * ‖x - x'‖ := by ring
  rw [h7]
  rw [abs_le] at h2 h3 h4 ⊢
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

end KDsec

end

section

variable {d : ℕ}

private instance irr_prob : IsProbabilityMeasure (gau d) := by unfold gau; infer_instance

private instance irr_openPos : (gau d).IsOpenPosMeasure := by
  have := (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  unfold gau
  infer_instance

private theorem irr_box_open (α β : E d) : IsOpen (box α β) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

private theorem irr_compact (ν : Measure (E d)) [IsFiniteMeasure ν] {B : Set (E d)}
    (hB : MeasurableSet B) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ⊆ B, IsCompact K ∧ ν.real B ≤ ν.real K + ε := by
  obtain ⟨K, hKB, hK, h⟩ := hB.exists_isCompact_lt_add (measure_ne_top ν B)
    (ENNReal.ofReal_pos.2 hε).ne'
  refine ⟨K, hKB, hK, ?_⟩
  have := ENNReal.toReal_mono (by finiteness) h.le
  rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal hε.le] at this

section KDsec

variable {c : E d → E d} {p : ℝ → E d → Measure (E d)}
  {q : E d → E d → ℝ → E d → Measure (E d)}

private theorem irr_mass (K : KD d c p q) {α β : E d} (hα : ∀ i, 0 < α i) (t : ℝ) (x : E d) :
    q α β t x univ ≤ 1 :=
  (K.q_le α β hα t x univ).trans (K.p_le t x)

/-- Short time lower bound for open sets, by comparison with Brownian motion. -/
private theorem q_lower (K : KD d c p q) {α β : E d} (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ box α β, ∀ B : Set (E d), IsOpen B →
      B ⊆ box α β →
      (gau d).real {y | x + √s • y ∈ B} - (gau d).real {y | x + √s • y ∉ box α β} - C * √s ≤
        (q α β s x).real B := by
  obtain ⟨C, hC, H⟩ := q_short K hα hαβ
  refine ⟨C, hC, fun s hs x hx B hB hBb => ?_⟩
  have : IsFiniteMeasure (q α β s x) := ⟨(irr_mass K hα s x).trans_lt ENNReal.one_lt_top⟩
  have hq1 : (q α β s x).real univ ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top (irr_mass K hα s x)
  have hφ : Continuous fun y : E d => x + √s • y := by fun_prop
  set O : Set (E d) := {y | x + √s • y ∉ box α β}
  have hO : MeasurableSet O := hφ.measurable (irr_box_open α β).measurableSet.compl
  have hout : ∀ᵐ y ∂q α β s x, y ∈ box α β := K.q_supp α β s x
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- approximation by a sine function
  set e : ℝ := min 1 (ε / (C + 4))
  have he : 0 < e := lt_min one_pos (by positivity)
  have he' : e * (C + 4) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨T, hTB, hT, hTm⟩ := irr_compact (gau d) (hφ.measurable hB.measurableSet) he
  have hT' : IsCompact ((fun y : E d => x + √s • y) '' T) := hT.image hφ
  obtain ⟨h, h1, h2, h3, h4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hT' hB
    (image_subset_iff.2 hTB)
  obtain ⟨f, hf, hfh⟩ := SS_dense hαβ h.continuous h2 (h3.trans hBb) he
  have hfM : ∀ y ∈ box α β, |f y| ≤ 1 + e := fun y hy => by
    have := abs_le.1 (hfh y hy)
    exact abs_le.2 ⟨by linarith [(h4 y).1], by linarith [(h4 y).2]⟩
  have hfM' := SS_bound hαβ hf hfM
  have hfc : Continuous f := (SS_contDiff hf).continuous
  have hBi : Integrable (B.indicator (1 : E d → ℝ)) (q α β s x) :=
    (integrable_const (1 : ℝ)).indicator hB.measurableSet
  have hTi : Integrable (T.indicator (1 : E d → ℝ)) (gau d) :=
    (integrable_const (1 : ℝ)).indicator hT.measurableSet
  have hTe : Integrable (fun y => T.indicator (1 : E d → ℝ) y - e) (gau d) :=
    hTi.sub (integrable_const e)
  have hOi : Integrable (O.indicator fun _ => 1 + e) (gau d) :=
    (integrable_const (1 + e)).indicator hO
  have key := (abs_le.1 (H s hs x hx f hf (1 + e) hfM)).1
  have up : ∫ y, f y ∂q α β s x ≤ (q α β s x).real B + e := by
    calc ∫ y, f y ∂q α β s x ≤ ∫ y, (B.indicator 1 y + e) ∂q α β s x := by
          refine integral_mono_ae (.of_bound hfc.aestronglyMeasurable (1 + e) (.of_forall hfM'))
            (hBi.add (integrable_const e)) ?_
          filter_upwards [hout] with y hy
          have := (abs_le.1 (hfh y hy)).2
          by_cases hyB : y ∈ B
          · simp only [indicator_of_mem hyB, Pi.one_apply]; linarith [(h4 y).2]
          · have : h y = 0 := image_eq_zero_of_notMem_tsupport fun hy => hyB (h3 hy)
            simp only [indicator_of_notMem hyB]; linarith
      _ = (q α β s x).real B + (q α β s x).real univ * e := by
          rw [integral_add hBi (integrable_const e), integral_indicator_one hB.measurableSet,
            integral_const, smul_eq_mul]
      _ ≤ _ := by nlinarith
  have low : (gau d).real T - e - (1 + e) * (gau d).real O ≤ heat s f x := by
    calc _ = ∫ y, (T.indicator 1 y - e - O.indicator (fun _ => 1 + e) y) ∂gau d := by
          rw [integral_sub hTe hOi,
            integral_sub hTi (integrable_const e), integral_indicator_one hT.measurableSet,
            integral_indicator_const _ hO, integral_const, probReal_univ, one_smul, smul_eq_mul,
            mul_comm (1 + e)]
      _ ≤ _ := by
          refine integral_mono (hTe.sub hOi)
            (.of_bound (hfc.comp hφ).aestronglyMeasurable (1 + e)
              (.of_forall fun y => hfM' _)) fun y => ?_
          have hT1 : T.indicator (1 : E d → ℝ) y ≤ h (x + √s • y) := by
            by_cases hy : y ∈ T
            · simp [hy, h1 (mem_image_of_mem _ hy)]
            · simpa [hy] using (h4 _).1
          by_cases hy : y ∈ O
          · have := (abs_le.1 (hfM' (x + √s • y))).1
            have h5 := (h4 (x + √s • y)).1
            have : T.indicator (1 : E d → ℝ) y = 0 :=
              indicator_of_notMem (fun h => hy (hBb (hTB h))) _
            simp only [indicator_of_mem hy, this]
            linarith
          · have := (abs_le.1 (hfh (x + √s • y) (not_not.1 hy))).1
            simp only [indicator_of_notMem hy]
            linarith
  have hO1 : (gau d).real O ≤ 1 := measureReal_le_one
  have hs1 : √s ≤ 1 := Real.sqrt_le_one.2 hs.2
  have h6 : C * √s * (1 + e) ≤ C * √s + C * e := by
    nlinarith [mul_le_mul_of_nonneg_left hs1 (mul_pos hC he).le]
  have h7 : e * (gau d).real O ≤ e := mul_le_of_le_one_right he.le hO1
  have hTm' : (gau d).real {y | x + √s • y ∈ B} ≤ (gau d).real T + e := hTm
  linarith

end KDsec

end

section

/-! The semigroup of the kernels on the orthant: kernel integrals and short times. -/

variable {d : ℕ}

private theorem sgk_abs {S : Type*} [MeasurableSpace S] {m : Measure S} (hm : m univ ≤ 1)
    {f : S → ℝ}
    (hb : ∀ y, |f y| ≤ 1) : |∫ y, f y ∂m| ≤ 1 := by
  have : IsFiniteMeasure m := ⟨hm.trans_lt ENNReal.one_lt_top⟩
  have h := norm_integral_le_of_norm_le_const (μ := m) (f := f) (C := 1)
    (Eventually.of_forall hb)
  have h1 : m.real univ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hm)
  rw [Real.norm_eq_abs] at h
  linarith

private theorem sgk_meas {S : Type*} [MeasurableSpace S] {κ : S → Measure S} (hκ : Measurable κ)
    (h1 : ∀ y, κ y univ ≤ 1) {f : S → ℝ} (hf : Measurable f) :
    Measurable fun y => ∫ z, f z ∂κ y := by
  let k : ProbabilityTheory.Kernel S S := ⟨κ, hκ⟩
  have : ProbabilityTheory.IsFiniteKernel k := ⟨1, ENNReal.one_lt_top, h1⟩
  exact (hf.stronglyMeasurable.integral_kernel (κ := k)).measurable

private theorem sgk_int {S : Type*} [MeasurableSpace S] {m m' : Measure S} (hm : m univ ≤ 1)
    {κ : S → Measure S} (hκ : Measurable κ) (h1 : ∀ y, κ y univ ≤ 1)
    (h : ∀ A, MeasurableSet A → m' A = ∫⁻ y, κ y A ∂m) {f : S → ℝ} (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ 1) : ∫ y, f y ∂m' = ∫ y, ∫ z, f z ∂κ y ∂m := by
  have : IsFiniteMeasure m := ⟨hm.trans_lt ENNReal.one_lt_top⟩
  let k : ProbabilityTheory.Kernel S S := ⟨κ, hκ⟩
  have : ProbabilityTheory.IsFiniteKernel k := ⟨1, ENNReal.one_lt_top, h1⟩
  have e : m' = k.comp (ProbabilityTheory.Kernel.const Unit m) () := by
    ext A hA
    rw [ProbabilityTheory.Kernel.comp_apply' _ _ _ hA, h A hA]
    rfl
  rw [e, ProbabilityTheory.Kernel.integral_comp
    (Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hb))]
  rfl

private theorem sgk_sub {S : Type*} [MeasurableSpace S] {m m' : Measure S} (hm : m' univ ≤ 1)
    (hle : m ≤ m') {ε : ℝ} (h : 1 - ε ≤ m.real univ) {f : S → ℝ} (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ 1) : |(∫ y, f y ∂m') - ∫ y, f y ∂m| ≤ ε := by
  have : IsFiniteMeasure m' := ⟨hm.trans_lt ENNReal.one_lt_top⟩
  have : IsFiniteMeasure m := isFiniteMeasure_of_le m' hle
  have h1 : m'.real univ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hm)
  have e : m' = (m' - m) + m := (Measure.sub_add_cancel_of_le hle).symm
  have hi : ∀ n : Measure S, IsFiniteMeasure n → Integrable f n := fun n _ =>
    Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hb)
  have e1 : m'.real univ = (m' - m).real univ + m.real univ := by
    conv_lhs => rw [e]
    exact measureReal_add_apply
  have e2 : ∫ y, f y ∂m' = (∫ y, f y ∂(m' - m)) + ∫ y, f y ∂m := by
    conv_lhs => rw [e]
    exact integral_add_measure (hi _ inferInstance) (hi _ inferInstance)
  have h2 := norm_integral_le_of_norm_le_const (μ := m' - m) (f := f) (C := 1)
    (Eventually.of_forall hb)
  rw [Real.norm_eq_abs] at h2
  rw [e2, add_sub_cancel_right]
  linarith

private theorem sgk_near {S : Type*} [MeasurableSpace S] {m : Measure S} (hm : m univ ≤ 1)
    {B : Set S}
    (hB : MeasurableSet B) {ε : ℝ} (h : 1 - ε ≤ m.real B) {f : S → ℝ} (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ 1) {u : ℝ} (hu : |u| ≤ 1) (hn : ∀ y ∈ B, |f y - u| ≤ ε) :
    |(∫ y, f y ∂m) - u| ≤ 4 * ε := by
  have : IsFiniteMeasure m := ⟨hm.trans_lt ENNReal.one_lt_top⟩
  have h1 : m.real univ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hm)
  have h2 : m.real B ≤ m.real univ := measureReal_mono (subset_univ _)
  have h3 : m.real B + m.real Bᶜ = m.real univ := measureReal_add_measureReal_compl hB
  have h4 : ∫ y, (f y - u) ∂m = (∫ y, f y ∂m) - m.real univ * u := by
    rw [integral_sub (Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hb))
      (integrable_const _), integral_const, smul_eq_mul]
  have hi : Integrable (fun y => f y - u) m :=
    (Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hb)).sub
      (integrable_const _)
  have h5 := norm_setIntegral_le_of_norm_le_const (μ := m) (measure_lt_top m B)
    (f := fun y => f y - u) hn
  have h6 := norm_setIntegral_le_of_norm_le_const (μ := m) (measure_lt_top m Bᶜ)
    (f := fun y => f y - u) (C := 2) fun y _ => (abs_sub _ _).trans (by linarith [hb y])
  rw [← integral_add_compl hB hi] at h4
  rw [Real.norm_eq_abs] at h5 h6
  have h7 : |(1 - m.real univ) * u| ≤ 1 - m.real univ := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - m.real univ)]
    exact mul_le_of_le_one_right (by linarith) hu
  have h0 : 0 ≤ ε := by linarith
  have h8 : ε * m.real B ≤ ε := mul_le_of_le_one_right h0 (by linarith)
  rw [abs_le] at *
  constructor <;> linarith

private theorem sgk_sqrt {η : ℝ} (hη : 0 < η) : ∃ s₀ ∈ Ioc (0 : ℝ) 1, ∀ s ≤ s₀, √s ≤ η := by
  have h : 0 < min η 1 := lt_min hη one_pos
  refine ⟨min η 1 ^ 2, ⟨by positivity, pow_le_one₀ h.le (min_le_right _ _)⟩, fun s hs => ?_⟩
  exact (Real.sqrt_le_left h.le |>.2 hs).trans (min_le_left _ _)

private theorem sgk_box (x₀ : E d) {r : ℝ} (hr : 0 < r) :
    box (fun i => x₀ i - r) (fun i => x₀ i + r) = Metric.ball x₀ r := by
  simp_rw [ball_pi x₀ hr, Real.ball_eq_Ioo]
  rfl

private theorem sgk_gau (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ (gau d).real {y | R < ‖y‖} ≤ ε := by
  have : IsProbabilityMeasure (gau d) := by unfold gau; infer_instance
  have h := tendsto_measure_compl_closedBall_of_isTightMeasureSet
    (isTightMeasureSet_singleton (μ := gau d)) 0
  simp only [mem_singleton_iff, iSup_iSup_eq_left] at h
  obtain ⟨R, h1, h2⟩ := ((h.eventually_le_const (ENNReal.ofReal_pos.2 hε)).and
    (eventually_gt_atTop 0)).exists
  refine ⟨R, h2, ENNReal.toReal_le_of_le_ofReal hε.le (le_trans (measure_mono ?_) h1)⟩
  intro y hy
  simpa using hy

section KDsec

variable {c : E d → E d} {p : ℝ → E d → Measure (E d)}
  {q : E d → E d → ℝ → E d → Measure (E d)}

private theorem sgk_start (K : KD d c p q) {x₀ : E d} {r : ℝ} (hr : 0 < r) (hx : ∀ i, r < x₀ i)
    {ε : ℝ}
    (hε : 0 < ε) : ∃ s₀ ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc 0 s₀, ∀ x, ‖x - x₀‖ < r / 2 →
      1 - ε ≤ (q (fun i => x₀ i - r) (fun i => x₀ i + r) s x).real (Metric.ball x₀ r) := by
  have : IsProbabilityMeasure (gau d) := by unfold gau; infer_instance
  obtain ⟨C, hC, h⟩ := q_lower K (α := fun i => x₀ i - r) (β := fun i => x₀ i + r)
    (fun i => sub_pos.2 (hx i)) (fun i => by linarith)
  rw [sgk_box x₀ hr] at h
  obtain ⟨R, hR, hg⟩ := sgk_gau d (ε := ε / 4) (by positivity)
  obtain ⟨s₀, hs₀, hs⟩ := sgk_sqrt (η := min (r / (2 * R)) (ε / (2 * C))) (by positivity)
  refine ⟨s₀, hs₀, fun s hsm x hxr => ?_⟩
  have hs1 := (hs s hsm.2).trans (min_le_left _ _)
  have hs2 := (hs s hsm.2).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hs1 hs2
  have h1 := h s ⟨hsm.1, hsm.2.trans hs₀.2⟩ x
    (by rw [mem_ball_iff_norm]; linarith) _ Metric.isOpen_ball subset_rfl
  have hm : Measurable fun y : E d => x + √s • y := by fun_prop
  have h2 : (gau d).real {y | x + √s • y ∉ Metric.ball x₀ r} ≤ ε / 4 := by
    refine (measureReal_mono fun y hy => ?_).trans hg
    by_contra hy'
    refine hy ?_
    have h3 : ‖x + √s • y - x₀‖ ≤ ‖x - x₀‖ + √s * ‖y‖ := by
      rw [add_sub_right_comm]
      exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)])
    have h4 := mul_le_mul_of_nonneg_left (not_lt.1 hy') (Real.sqrt_nonneg s)
    rw [mem_ball_iff_norm]
    linarith
  have h3 := probReal_compl_eq_one_sub (μ := gau d) (hm (Metric.isOpen_ball (x := x₀)
    (ε := r)).measurableSet)
  change (gau d).real {y | x + √s • y ∉ Metric.ball x₀ r} =
    1 - (gau d).real {y | x + √s • y ∈ Metric.ball x₀ r} at h3
  linarith

end KDsec

end

section

variable {d : ℕ}

/-- Unit balls with centre in a compact set have Gaussian mass bounded below. -/
private theorem irr_gau_ball : ∃ g : ℝ, 0 < g ∧ ∀ v ∈ Metric.closedBall (0 : E d) 2,
    g ≤ (gau d).real (Metric.ball v 1) := by
  refine (isCompact_closedBall (0 : E d) 2).induction_on
    (p := fun S => ∃ g : ℝ, 0 < g ∧ ∀ v ∈ S, g ≤ (gau d).real (Metric.ball v 1))
    ⟨1, one_pos, by simp⟩ (fun S T hST ⟨g, hg, h⟩ => ⟨g, hg, fun v hv => h v (hST hv)⟩)
    (fun S T ⟨g, hg, h⟩ ⟨g', hg', h'⟩ => ⟨min g g', lt_min hg hg', fun v hv => hv.elim
      (fun hv => (min_le_left _ _).trans (h v hv))
      fun hv => (min_le_right _ _).trans (h' v hv)⟩) fun v _ => ?_
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds v one_half_pos),
    (gau d).real (Metric.ball v (1 / 2)),
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos _ ⟨v, by simp⟩).ne' (by finiteness),
    fun u hu => measureReal_mono (Metric.ball_subset_ball' ?_)⟩
  rw [Metric.mem_ball, dist_comm] at hu
  linarith

section KDsec

variable {c : E d → E d} {p : ℝ → E d → Measure (E d)}
  {q : E d → E d → ℝ → E d → Measure (E d)}

/-- One short step of the chain. -/
private theorem irr_step (K : KD d c p q) {α β : E d} (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i)
    {δ : ℝ} (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧ ∀ s, 0 < s → √s ≤ η → ∀ z z' : E d,
      Metric.ball z δ ⊆ box α β → Metric.ball z' √s ⊆ box α β → dist z' z ≤ 2 * √s →
        0 < q α β s z (Metric.ball z' √s) := by
  obtain ⟨C, hC, H⟩ := q_lower K hα hαβ
  obtain ⟨g, hg, hball⟩ := irr_gau_ball (d := d)
  obtain ⟨T, -, hT, hTg⟩ := irr_compact (gau d) MeasurableSet.univ (half_pos hg)
  obtain ⟨R, hR, hTR⟩ := hT.isBounded.subset_closedBall_lt 0 0
  refine ⟨min 1 (min (g / (4 * C)) (δ / (2 * R))), by positivity, fun s hs hsη z z' hz hz' h => ?_⟩
  have hr : 0 < √s := Real.sqrt_pos.2 hs
  have h1 : √s ≤ 1 := hsη.trans (min_le_left _ _)
  have h2 := (le_div_iff₀ (by positivity)).1
    (hsη.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h3 := (le_div_iff₀ (by positivity)).1
    (hsη.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have key := H s ⟨hs.le, Real.sqrt_le_one.1 h1⟩ z (hz (Metric.mem_ball_self hδ)) _
    Metric.isOpen_ball hz'
  have low : g ≤ (gau d).real {y | z + √s • y ∈ Metric.ball z' √s} := by
    refine (hball ((√s)⁻¹ • (z' - z)) ?_).trans (measureReal_mono fun y hy => ?_)
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
        ← dist_eq_norm, inv_mul_le_iff₀ hr]
      linarith
    · have e : z + √s • y - z' = √s • (y - (√s)⁻¹ • (z' - z)) := by
        rw [smul_sub, smul_inv_smul₀ hr.ne']; abel
      rw [mem_ofPred, mem_ball_iff_norm, e, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr (mem_ball_iff_norm.1 hy)
  have out : (gau d).real {y | z + √s • y ∉ box α β} ≤ g / 2 := by
    have hsub : {y | z + √s • y ∉ box α β} ⊆ Tᶜ := fun y hy hyT => hy <| hz <| by
      have := mem_closedBall_zero_iff.1 (hTR hyT)
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith
    refine (measureReal_mono hsub).trans ?_
    rw [probReal_compl_eq_one_sub hT.measurableSet]
    rw [probReal_univ] at hTg
    linarith
  exact (ENNReal.toReal_pos_iff.1 (show 0 < (q α β s z).real _ by nlinarith)).1

private theorem q_irred (K : KD d c p q) {α β : E d} (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i)
    {x : E d} (hx : x ∈ box α β) {t : ℝ} (ht : 0 < t) {B : Set (E d)} (hB : IsOpen B)
    (hne : (B ∩ box α β).Nonempty) : 0 < q α β t x B := by
  obtain ⟨y, hyB, hy⟩ := hne
  have ho := irr_box_open α β
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.isOpen_iff.1 ho x hx
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.isOpen_iff.1 (hB.inter ho) y ⟨hyB, hy⟩
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ > 0, 2 * δ ≤ δ₁ ∧ 2 * δ ≤ δ₂ :=
    ⟨min δ₁ δ₂ / 2, by positivity, by linarith [min_le_left δ₁ δ₂],
      by linarith [min_le_right δ₁ δ₂]⟩
  -- the segment from `x` to `y` has distance at least `2 δ` from the complement of the box
  have seg : ∀ u ∈ Icc (0 : ℝ) 1, Metric.ball (x + u • (y - x)) (2 * δ) ⊆ box α β := by
    intro u hu z hz
    have hc : Convex ℝ (box α β) := convex_pi fun i _ => convex_Ioo _ _
    rw [mem_ball_iff_norm] at hz
    have := hc.add_smul_sub_mem (h₁ (show x + (z - (x + u • (y - x))) ∈ _ from
        mem_ball_iff_norm.2 (by rw [add_sub_cancel_left]; exact hz.trans_le hδ1)))
      (h₂ (show y + (z - (x + u • (y - x))) ∈ _ from
        mem_ball_iff_norm.2 (by rw [add_sub_cancel_left]; exact hz.trans_le hδ2))).2 hu
    convert this using 1
    rw [add_sub_add_right_eq_sub]
    abel
  obtain ⟨η, hη, step⟩ := irr_step K hα hαβ hδ
  -- choose the number of steps
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (max (t / (min η δ) ^ 2) (dist y x ^ 2 / t)))
  have hn1 : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn0 : (0 : ℝ) < n := one_pos.trans hn1
  have hn2 := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn
  have hn3 := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn
  have hs : 0 < t / n := by positivity
  have hsm : √(t / n) ≤ min η δ := by
    rw [Real.sqrt_le_left (by positivity), div_le_iff₀ hn0]
    rw [div_lt_iff₀ (by positivity)] at hn2
    linarith
  have hsd : dist y x / n ≤ √(t / n) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_lt_iff₀ ht] at hn3
    rw [div_pow, div_le_div_iff₀ (by positivity) hn0]
    nlinarith
  set s := t / n
  have hr : 0 < √s := Real.sqrt_pos.2 hs
  have chain : ∀ k : ℕ, k ≤ n →
      0 < q α β (k * s) x (Metric.ball (x + ((k : ℝ) / n) • (y - x)) √s) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.cast_zero, zero_mul, K.q_zero α β hα x hx]
      simp [hr]
    | succ k ih =>
      intro hk
      have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      have ih := ih (by lia)
      have mem : ∀ j : ℝ, 0 ≤ j → j ≤ n → j / n ∈ Icc (0 : ℝ) 1 := fun j h0 h1 =>
        ⟨by positivity, (div_le_one hn0).2 h1⟩
      have hm : Measurable fun z => q α β s z
          (Metric.ball (x + (((k : ℝ) + 1) / n) • (y - x)) √s) :=
        (Measure.measurable_coe measurableSet_ball).comp
          ((K.q_meas α β).comp measurable_prodMk_left)
      rw [Nat.cast_succ, add_mul, one_mul, q_semi K hα hαβ (by positivity) hs.le x
        measurableSet_ball, lintegral_pos_iff_support hm]
      refine ih.trans_le (measure_mono fun z hz => ?_)
      rw [Metric.mem_ball] at hz
      refine (step s hs (hsm.trans (min_le_left _ _)) z _ ?_ ?_ ?_).ne'
      · exact (Metric.ball_subset_ball' (by linarith [hsm.trans (min_le_right _ _)])).trans
          (seg _ (mem k (by positivity) (by linarith)))
      · exact (Metric.ball_subset_ball (by linarith [hsm.trans (min_le_right _ _)])).trans
          (seg _ (mem (k + 1) (by positivity) hk'))
      · have : dist (x + (((k : ℝ) + 1) / n) • (y - x)) (x + ((k : ℝ) / n) • (y - x)) =
            dist y x / n := by
          rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, dist_eq_norm, ← sub_div,
            add_sub_cancel_left, Real.norm_of_nonneg (by positivity)]
          ring
        linarith [dist_triangle_right (x + (((k : ℝ) + 1) / n) • (y - x)) z
          (x + ((k : ℝ) / n) • (y - x))]
  have fin := chain n le_rfl
  rw [mul_div_cancel₀ t hn0.ne', div_self hn0.ne', one_smul, add_sub_cancel] at fin
  refine fin.trans_le (measure_mono fun z hz => (h₂ ?_).1)
  exact Metric.ball_subset_ball (by linarith [hsm.trans (min_le_right _ _)]) hz

end KDsec

end

section

/-! The semigroup of the kernels on the orthant: assembly. -/

variable {d : ℕ}

section Abstract

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {P : ℝ → S → Measure S}

/-- Continuity in time from equicontinuity and short time concentration. -/
private theorem sgk_time [OpensMeasurableSpace S] (meas : Measurable fun z : ℝ × S => P z.1 z.2)
    (mass : ∀ t x, P t x univ ≤ 1)
    (semi : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ x A, MeasurableSet A →
      P (s + t) x A = ∫⁻ y, P t y A ∂P s x)
    (equi : ∀ T : ℝ, 0 < T → ∀ x₀ : S, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝 x₀, ∀ t, T ≤ t →
      ∀ h : S → ℝ, Measurable h → (∀ y, |h y| ≤ 1) →
        |(∫ y, h y ∂P t x) - ∫ y, h y ∂P t x₀| ≤ ε)
    (short : ∀ x, ∀ U ∈ 𝓝 x, ∀ ε : ℝ, 0 < ε → ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s ∈ Icc 0 s₀,
      1 - ε ≤ (P s x).real U) (x : S) {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t' in 𝓝 t, ∀ h : S → ℝ, Measurable h → (∀ y, |h y| ≤ 1) →
      |(∫ y, h y ∂P t' x) - ∫ y, h y ∂P t x| ≤ ε := by
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (equi (t / 2) (by positivity) x (ε / 4)
    (by positivity))
  obtain ⟨s₀, hs₀, hs⟩ := short x U (hUo.mem_nhds hxU) (ε / 4) (by positivity)
  have key : ∀ a b, t / 2 ≤ a → a ≤ b → b - a ≤ s₀ → ∀ h : S → ℝ, Measurable h →
      (∀ y, |h y| ≤ 1) → |(∫ y, h y ∂P b x) - ∫ y, h y ∂P a x| ≤ ε := by
    intro a b ha hab hb h hh hb1
    have ma : Measurable (P a) := meas.comp measurable_prodMk_left
    have e := sgk_int (mass (b - a) x) ma (mass a) (fun A hA =>
      semi (b - a) a (sub_nonneg.2 hab) (by linarith) x A hA) hh hb1
    rw [sub_add_cancel] at e
    rw [e]
    refine (sgk_near (mass _ _) hUo.measurableSet (hs _ ⟨sub_nonneg.2 hab, hb⟩)
      (sgk_meas ma (mass a) hh) (fun y => sgk_abs (mass a y) hb1) (sgk_abs (mass a x) hb1)
      fun y hy => hU y hy a ha h hh hb1).trans (by linarith)
  filter_upwards [Metric.ball_mem_nhds t (lt_min (half_pos ht) hs₀)] with t' ht' h hh hb
  rw [Metric.mem_ball, Real.dist_eq, lt_min_iff, abs_lt, abs_lt] at ht'
  rcases le_total t t' with h1 | h1
  · exact key t t' (by linarith) h1 (by linarith) h hh hb
  · rw [abs_sub_comm]
    exact key t' t (by linarith) h1 (by linarith) h hh hb

/-- Uniform tightness for starting points in a compact set and times in a compact interval. -/
private theorem sgk_dini [BorelSpace S] [T2Space S] [SigmaCompactSpace S]
    (mass : ∀ t x, P t x univ ≤ 1)
    (equi : ∀ T : ℝ, 0 < T → ∀ x₀ : S, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝 x₀, ∀ t, T ≤ t →
      ∀ h : S → ℝ, Measurable h → (∀ y, |h y| ≤ 1) →
        |(∫ y, h y ∂P t x) - ∫ y, h y ∂P t x₀| ≤ ε)
    (time : ∀ x : S, ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε → ∀ᶠ t' in 𝓝 t,
      ∀ h : S → ℝ, Measurable h → (∀ y, |h y| ≤ 1) →
        |(∫ y, h y ∂P t' x) - ∫ y, h y ∂P t x| ≤ ε)
    {K : Set S} (hK : IsCompact K) {a b : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ z ∈ K ×ˢ Icc a b, P z.2 z.1 (compactCovering S n)ᶜ ≤ ENNReal.ofReal ε := by
  have fin : ∀ t x, IsFiniteMeasure (P t x) := fun t x => ⟨(mass t x).trans_lt ENNReal.one_lt_top⟩
  have hA : ∀ n, MeasurableSet (compactCovering S n)ᶜ := fun n =>
    (isCompact_compactCovering S n).measurableSet.compl
  refine (hK.prod isCompact_Icc).induction_on
    (p := fun s => ∃ n, ∀ z ∈ s, P z.2 z.1 (compactCovering S n)ᶜ ≤ ENNReal.ofReal ε)
    ⟨0, by simp⟩ (fun s t hst ⟨n, hn⟩ => ⟨n, fun z hz => hn z (hst hz)⟩) ?_ ?_
  · rintro s t ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m, fun z hz => ?_⟩
    rcases hz with hz | hz
    · exact (measure_mono (compl_subset_compl.2
        (compactCovering_subset S (le_max_left n m)))).trans (hn z hz)
    · exact (measure_mono (compl_subset_compl.2
        (compactCovering_subset S (le_max_right n m)))).trans (hm z hz)
  rintro ⟨x, t⟩ ⟨-, ht⟩
  have ht0 : 0 < t := ha.trans_le ht.1
  have h1 := tendsto_measure_iInter_atTop (μ := P t x) (fun n => (hA n).nullMeasurableSet)
    (fun n m h => compl_subset_compl.2 (compactCovering_subset S h)) ⟨0, measure_ne_top _ _⟩
  rw [← compl_iUnion, iUnion_compactCovering, compl_univ, measure_empty] at h1
  obtain ⟨n, hn⟩ := (h1.eventually_le_const
    (ENNReal.ofReal_pos.2 (by positivity : 0 < ε / 3))).exists
  replace hn := ENNReal.toReal_le_of_le_ofReal (by positivity) hn
  let h : S → ℝ := (compactCovering S n)ᶜ.indicator 1
  have hh : Measurable h := measurable_one.indicator (hA n)
  have hb : ∀ y, |h y| ≤ 1 := fun y => by
    by_cases hy : y ∈ (compactCovering S n)ᶜ <;> simp [h, hy]
  have hi : ∀ s y, ∫ z, h z ∂P s y = (P s y).real (compactCovering S n)ᶜ := fun s y =>
    integral_indicator_one (hA n)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds (equi (t / 2) (by positivity) x (ε / 3)
    (by positivity)) ((time x t ht0 (ε / 3) (by positivity)).and
      (eventually_ge_nhds (half_lt_self ht0)))), n, fun z hz => ?_⟩
  have h2 := hz.1 z.2 hz.2.2 h hh hb
  have h3 := hz.2.1 h hh hb
  rw [hi, hi, abs_le] at h2 h3
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε.le]
  change (P z.2 z.1).real _ ≤ ε
  change (P t x).real _ ≤ ε / 3 at hn
  linarith [h2.2, h3.2]

/-- Tightness at a fixed time from tightness of time averages. -/
private theorem sgk_tight [BorelSpace S] [T2Space S] [SigmaCompactSpace S]
    (meas : Measurable fun z : ℝ × S => P z.1 z.2) (mass : ∀ t x, P t x univ ≤ 1)
    (semi : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ x A, MeasurableSet A →
      P (s + t) x A = ∫⁻ y, P t y A ∂P s x)
    (dini : ∀ K : Set S, IsCompact K → ∀ a b : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε →
      ∃ n, ∀ z ∈ K ×ˢ Icc a b, P z.2 z.1 (compactCovering S n)ᶜ ≤ ENNReal.ofReal ε)
    (avg : ∀ ε : ℝ, 0 < ε → ∃ K : Set S, IsCompact K ∧ ∀ x,
      ∫⁻ s in Icc (0 : ℝ) 1, P s x Kᶜ ≤ ENNReal.ofReal ε) {t : ℝ} (ht : 0 < t) {ε : ℝ}
    (hε : 0 < ε) : ∃ K : Set S, IsCompact K ∧ ∀ x, P t x Kᶜ ≤ ENNReal.ofReal ε := by
  have hτ : 0 < min (t / 2) 1 := by positivity
  obtain ⟨K, hK, h⟩ := avg (ε / 2 * min (t / 2) 1) (by positivity)
  obtain ⟨n, hn⟩ := dini K hK (t / 2) t (by positivity) (ε / 2) (by positivity)
  refine ⟨_, isCompact_compactCovering S n, fun x => ?_⟩
  have h1 : ∫⁻ s in Icc 0 (min (t / 2) 1), P s x Kᶜ ≤ ENNReal.ofReal (ε / 2 * min (t / 2) 1) :=
    (lintegral_mono_set (Icc_subset_Icc_right (min_le_right _ _))).trans (h x)
  obtain ⟨s, hs, h2⟩ := exists_le_setLAverage (μ := volume) (s := Icc 0 (min (t / 2) 1))
    (f := fun s => P s x Kᶜ) (by simpa using ht) measure_Icc_lt_top.ne
    ((Measure.measurable_coe hK.measurableSet.compl).comp
      (meas.comp measurable_prodMk_right)).aemeasurable
  have h3 : P s x Kᶜ ≤ ENNReal.ofReal (ε / 2) := by
    refine h2.trans ?_
    rw [setLAverage_eq]
    refine ENNReal.div_le_of_le_mul (h1.trans ?_)
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_mul (by positivity)]
  have hs2 : s ≤ t / 2 := hs.2.trans (min_le_left _ _)
  have e := semi s (t - s) hs.1 (by linarith) x _
    (isCompact_compactCovering S n).measurableSet.compl
  rw [add_sub_cancel] at e
  rw [e]
  calc ∫⁻ y, P (t - s) y (compactCovering S n)ᶜ ∂P s x
      ≤ ∫⁻ y, (ENNReal.ofReal (ε / 2) + Kᶜ.indicator 1 y) ∂P s x := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ K
        · exact (hn (y, t - s) ⟨hy, by constructor <;> linarith [hs.1]⟩).trans le_self_add
        · have h4 : Kᶜ.indicator (1 : S → ℝ≥0∞) y = 1 := indicator_of_mem hy _
          rw [h4]
          exact ((measure_mono (subset_univ _)).trans (mass _ _)).trans le_add_self
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        rw [lintegral_add_left measurable_const, lintegral_const,
          lintegral_indicator_one hK.measurableSet.compl]
        exact add_le_add (mul_le_of_le_one_right' (mass s x)) h3
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end Abstract

section KDsec

variable {c : E d → E d} {p : ℝ → E d → Measure (E d)}
  {q : E d → E d → ℝ → E d → Measure (E d)}

private theorem sgk_open : IsOpen (orthant d) := by
  simp only [orthant, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

private theorem sgk_rad {x : E d} (hx : x ∈ orthant d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r, 0 < r ∧ r ≤ δ ∧ ∀ i, r < x i := by
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, r < x i :=
    eventually_all.2 fun i => (eventually_lt_nhds (hx i)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, ⟨h1, h2⟩, h3⟩ := ((h.and ((eventually_le_nhds hδ).filter_mono
    nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  exact ⟨r, h3, h2, h1⟩

private theorem sgk_equi (K : KD d c p q) {T : ℝ} (hT : 0 < T) {x₀ : E d} (hx₀ : x₀ ∈ orthant d)
    {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ x in 𝓝 x₀, ∀ t, T ≤ t → ∀ h : E d → ℝ, Measurable h →
      (∀ y, |h y| ≤ 1) → |(∫ y, h y ∂p t x) - ∫ y, h y ∂p t x₀| ≤ ε := by
  obtain ⟨r, hr, -, hrx⟩ := sgk_rad hx₀ one_pos
  have hα : ∀ i, 0 < x₀ i - r := fun i => sub_pos.2 (hrx i)
  obtain ⟨C, hC, hq⟩ := q_lip K (α := fun i => x₀ i - r) (β := fun i => x₀ i + r) hα
    fun i => by linarith
  obtain ⟨s₀, hs₀, hs⟩ := sgk_start K hr hrx (ε := ε / 4) (by positivity)
  obtain ⟨s₁, hs₁, hs'⟩ := sgk_sqrt (η := ε / (4 * C)) (by positivity)
  rw [sgk_box x₀ hr] at hq
  have hs0 : 0 < min (min s₀ s₁) T := lt_min (lt_min hs₀.1 hs₁.1) hT
  have hle : min (min s₀ s₁) T ≤ s₀ := (min_le_left _ _).trans (min_le_left _ _)
  have h1 := hs' _ ((min_le_left _ T).trans (min_le_right s₀ s₁))
  have h2 : min (min s₀ s₁) T ≤ T := min_le_right _ _
  generalize min (min s₀ s₁) T = s at hs0 hle h1 h2
  have hsq : 0 < √s := Real.sqrt_pos.2 hs0
  rw [le_div_iff₀ (by positivity)] at h1
  filter_upwards [Metric.ball_mem_nhds x₀ (lt_min (half_pos hr)
    (by positivity : 0 < ε / (4 * C) * √s)), sgk_open.mem_nhds hx₀] with x hx hxo t ht h
    hh hb
  rw [mem_ball_iff_norm, lt_min_iff] at hx
  have ma : Measurable (p (t - s)) := K.p_meas.comp measurable_prodMk_left
  have hg := sgk_meas ma (K.p_le _) hh
  have hg1 : ∀ y, |∫ z, h z ∂p (t - s) y| ≤ 1 := fun y => sgk_abs (K.p_le _ y) hb
  have e : ∀ y ∈ orthant d, ∫ z, h z ∂p t y = ∫ z, ∫ z', h z' ∂p (t - s) z ∂p s y := by
    intro y hy
    refine sgk_int (K.p_le s y) ma (K.p_le _) (fun A hA => ?_) hh hb
    rw [← p_semi K hs0.le (by linarith) hy hA, add_sub_cancel]
  have near : ∀ y, ‖y - x₀‖ < r / 2 → |(∫ z, ∫ z', h z' ∂p (t - s) z ∂p s y) -
      ∫ z, ∫ z', h z' ∂p (t - s) z ∂q (fun i => x₀ i - r) (fun i => x₀ i + r) s y| ≤ ε / 4 := by
    intro y hy
    have hf : IsFiniteMeasure (q (fun i => x₀ i - r) (fun i => x₀ i + r) s y) :=
      ⟨((K.q_le _ _ hα s y univ).trans (K.p_le s y)).trans_lt ENNReal.one_lt_top⟩
    exact sgk_sub (K.p_le s y) (K.q_le _ _ hα s y) ((hs s ⟨hs0.le, hle⟩ y hy).trans
      (measureReal_mono (subset_univ _))) hg hg1
  have h3 := near x hx.1
  have h4 := near x₀ (by simpa using hr)
  have h5 := hq s ⟨hs0, hle.trans hs₀.2⟩ s le_rfl x (by rw [mem_ball_iff_norm]; linarith) x₀
    (Metric.mem_ball_self hr) _ hg hg1
  have h6 : C * (√s + ‖x - x₀‖ / √s) ≤ ε / 2 := by
    have h7 := hx.2.le
    rw [← div_le_iff₀ hsq, le_div_iff₀ (by positivity)] at h7
    linarith
  rw [e x hxo, e x₀ hx₀]
  rw [abs_le] at *
  constructor <;> linarith

private theorem sgk_short (K : KD d c p q) {x : E d} (hx : x ∈ orthant d) {U : Set (E d)}
    (hU : U ∈ 𝓝 x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s ∈ Icc 0 s₀, 1 - ε ≤ (p s x).real U := by
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨r, hr, hrδ, hrx⟩ := sgk_rad hx hδ
  obtain ⟨s₀, hs₀, hs⟩ := sgk_start K hr hrx hε
  refine ⟨s₀, hs₀.1, fun s hs1 => (hs s hs1 x (by simpa using hr)).trans ?_⟩
  refine ENNReal.toReal_mono (((measure_mono (subset_univ _)).trans
    (K.p_le s x)).trans_lt ENNReal.one_lt_top).ne ?_
  exact (K.q_le _ _ (fun i => sub_pos.2 (hrx i)) s x _).trans
    (measure_mono ((Metric.ball_subset_ball hrδ).trans h))

private theorem sgk_irred (K : KD d c p q) {t : ℝ} (ht : 0 < t) {x : E d} (hx : x ∈ orthant d)
    {U : Set (E d)} (hU : IsOpen U) {y : E d} (hyU : y ∈ U) (hy : y ∈ orthant d) :
    0 < p t x U := by
  have hα : ∀ i, 0 < min (x i) (y i) / 2 := fun i => half_pos (lt_min (hx i) (hy i))
  have h1 : ∀ i, min (x i) (y i) / 2 < x i := fun i => by
    linarith [hα i, min_le_left (x i) (y i)]
  have h2 : ∀ i, min (x i) (y i) / 2 < y i := fun i => by
    linarith [hα i, min_le_right (x i) (y i)]
  have h3 : ∀ i, x i < max (x i) (y i) + 1 := fun i => by linarith [le_max_left (x i) (y i)]
  have h4 : ∀ i, y i < max (x i) (y i) + 1 := fun i => by linarith [le_max_right (x i) (y i)]
  exact (q_irred K hα (fun i => (h1 i).trans (h3 i)) (fun i _ => ⟨h1 i, h3 i⟩) ht hU
    ⟨y, hyU, fun i _ => ⟨h2 i, h4 i⟩⟩).trans_le (K.q_le _ _ hα t x U)

/-- The kernels on the orthant form a strong Feller, irreducible, tight semigroup. -/
private theorem SG_of_KD (K : KD d c p q) (hT : TightAvg p) : SG (pX p) := by
  have hO : MeasurableSet (orthant d) := sgk_open.measurableSet
  have me : MeasurableEmbedding (Subtype.val : orthant d → E d) := .subtype_coe hO
  have ap : ∀ t x A, pX p t x A = p t x.1 (Subtype.val '' A) := fun t x A => me.comap_apply _ _
  have sup : ∀ t x, (p t x).restrict (orthant d) = p t x := fun t x =>
    Measure.restrict_eq_self_of_ae_mem (K.p_supp t x)
  have ex : ∀ h : orthant d → ℝ, Measurable h → (∀ y, |h y| ≤ 1) → ∃ h' : E d → ℝ,
      Measurable h' ∧ (∀ y, |h' y| ≤ 1) ∧ ∀ t x, ∫ y, h y ∂pX p t x = ∫ y, h' y ∂p t x.1 := by
    intro h hh hb
    have e : ∀ y : orthant d, Function.extend Subtype.val h 0 y.1 = h y := fun y =>
      Subtype.val_injective.extend_apply h 0 y
    refine ⟨Function.extend Subtype.val h 0, me.measurable_extend hh measurable_zero,
      fun y => ?_, fun t x => ?_⟩
    · by_cases hy : y ∈ orthant d
      · exact (congrArg _ (e ⟨y, hy⟩)).trans_le (hb _)
      · rw [Function.extend_apply' _ _ _ fun ⟨z, hz⟩ => hy (hz ▸ z.2)]
        simp
    · simp_rw [← e]
      rw [pX, integral_subtype_comap hO, sup]
  have meas : Measurable fun z : ℝ × orthant d => pX p z.1 z.2 := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp_rw [ap]
    exact (Measure.measurable_coe (me.measurableSet_image.2 hA)).comp
      (K.p_meas.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)))
  have mass : ∀ t x, pX p t x univ ≤ 1 := fun t x => by
    rw [ap]
    exact (measure_mono (subset_univ _)).trans (K.p_le t x)
  have semi : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ x A, MeasurableSet A →
      pX p (s + t) x A = ∫⁻ y, pX p t y A ∂pX p s x := by
    intro s t hs ht x A hA
    simp_rw [ap]
    rw [p_semi K hs ht x.2 (me.measurableSet_image.2 hA), pX,
      lintegral_subtype_comap hO fun y => p t y (Subtype.val '' A), sup]
  have equi : ∀ T : ℝ, 0 < T → ∀ x₀ : orthant d, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝 x₀, ∀ t, T ≤ t →
      ∀ h : orthant d → ℝ, Measurable h → (∀ y, |h y| ≤ 1) →
        |(∫ y, h y ∂pX p t x) - ∫ y, h y ∂pX p t x₀| ≤ ε := by
    intro T hT x₀ ε hε
    filter_upwards [(continuous_subtype_val.tendsto x₀).eventually (sgk_equi K hT x₀.2 hε)]
      with x hx t ht h hh hb
    obtain ⟨h', hh', hb', e⟩ := ex h hh hb
    rw [e, e]
    exact hx t ht h' hh' hb'
  have time : ∀ x : orthant d, ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε → ∀ᶠ t' in 𝓝 t,
      ∀ h : orthant d → ℝ, Measurable h → (∀ y, |h y| ≤ 1) →
        |(∫ y, h y ∂pX p t' x) - ∫ y, h y ∂pX p t x| ≤ ε := by
    refine fun x t ht ε hε => sgk_time meas mass semi equi (fun x U hU ε hε => ?_) x ht hε
    simp_rw [measureReal_def, ap]
    exact sgk_short K x.2 (sgk_open.isOpenEmbedding_subtypeVal.image_mem_nhds.2 hU) hε
  have : LocallyCompactSpace (orthant d) := sgk_open.locallyCompactSpace
  refine ⟨meas, mass, fun x => ?_, semi, equi, time, fun t ht x U hU ⟨y, hy⟩ => ?_,
    fun t ht ε hε => sgk_tight meas mass semi
      (fun A hA a b ha ε hε => sgk_dini mass equi time hA ha hε) (fun ε hε => ?_) ht hε⟩
  · ext A hA
    rw [ap, K.p_zero _ x.2, Measure.dirac_apply' _ (me.measurableSet_image.2 hA),
      Measure.dirac_apply' _ hA]
    exact indicator_image Subtype.val_injective
  · rw [ap]
    exact sgk_irred K ht x.2 (sgk_open.isOpenMap_subtype_val U hU) (mem_image_of_mem _ hy) y.2
  · obtain ⟨a, b, ha, h⟩ := hT ε hε
    refine ⟨Subtype.val ⁻¹' Icc a b, ?_, fun x => (lintegral_mono fun s => ?_).trans (h x x.2)⟩
    · rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2]
      · exact isCompact_Icc
      · exact fun y hy i => (ha i).trans_le (hy.1 i)
    · rw [ap]
      exact measure_mono (image_subset_iff.2 fun y hy => hy)

end KDsec

end

section

variable {d : ℕ}

/-- Integral of a bounded function against a mixture of kernels. -/
private theorem wea_bind {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup F]
    [NormedSpace ℝ F] (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsFiniteKernel κ]
    (ρ : Measure X) [IsFiniteMeasure ρ] {h : Y → F} (hm : StronglyMeasurable h) {C : ℝ}
    (hC : ∀ y, ‖h y‖ ≤ C) : ∫ y, h y ∂ρ.bind κ = ∫ x, ∫ y, h y ∂κ x ∂ρ := by
  have e : ρ.bind κ = (κ.comp (ProbabilityTheory.Kernel.const Unit ρ)) () := by
    rw [ProbabilityTheory.Kernel.comp_apply, ProbabilityTheory.Kernel.const_apply]
  rw [e, ProbabilityTheory.Kernel.integral_comp, ProbabilityTheory.Kernel.const_apply]
  exact Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hC)

private theorem wea_le {Y F : Type*} [MeasurableSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : Measure Y} (hm : m univ ≤ 1) {h : Y → F} {C : ℝ} (h0 : 0 ≤ C) (hC : ∀ y, ‖h y‖ ≤ C) :
    ‖∫ y, h y ∂m‖ ≤ C := by
  have : IsFiniteMeasure m := ⟨hm.trans_lt ENNReal.one_lt_top⟩
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hC)).trans ?_
  exact mul_le_of_le_one_right h0 (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hm))

/-- Exponential weight on `(0, t]`. -/
private def wea_dens (N t r : ℝ) : ℝ≥0∞ :=
  (Ioc 0 t).indicator (fun r => ENNReal.ofReal (Real.exp (-N * (t - r)))) r

private theorem wea_dens_meas (N : ℝ) : Measurable fun z : ℝ × ℝ => wea_dens N z.1 z.2 := by
  have hs : MeasurableSet {z : ℝ × ℝ | 0 < z.2 ∧ z.2 ≤ z.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have : (fun z : ℝ × ℝ => wea_dens N z.1 z.2) = {z : ℝ × ℝ | 0 < z.2 ∧ z.2 ≤ z.1}.indicator
      fun z => ENNReal.ofReal (Real.exp (-N * (z.1 - z.2))) := by
    ext z
    simp only [wea_dens, indicator, mem_Ioc, mem_ofPred_eq]
  rw [this]
  exact Measurable.indicator (by fun_prop) hs

private theorem wea_dens_meas' (N t : ℝ) : Measurable (wea_dens N t) :=
  (wea_dens_meas N).comp (measurable_const.prodMk measurable_id)

private theorem wea_exp_deriv (N t r : ℝ) :
    HasDerivAt (fun r => Real.exp (-N * (t - r))) (N * Real.exp (-N * (t - r))) r :=
  (((hasDerivAt_id r).const_sub t).const_mul (-N)).exp.congr_deriv (by simp [mul_comm])

private theorem wea_dens_mass {N : ℝ} (hN : 1 ≤ N) (t : ℝ) :
    volume.withDensity (wea_dens N t) univ ≤ 1 := by
  rw [withDensity_apply _ .univ, Measure.restrict_univ]
  unfold wea_dens
  rw [lintegral_indicator measurableSet_Ioc]
  rcases le_or_gt t 0 with h | h
  · simp [Ioc_eq_empty (not_lt.2 h)]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((by fun_prop : Continuous fun r : ℝ => Real.exp (-N * (t - r))).integrableOn_Ioc)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← intervalIntegral.integral_of_le h.le]
  have hN0 : N ≠ 0 := by linarith
  have h1 : ∀ r ∈ uIcc 0 t, HasDerivAt (fun r => Real.exp (-N * (t - r)) / N)
      (Real.exp (-N * (t - r))) r := fun r _ =>
    ((wea_exp_deriv N t r).div_const N).congr_deriv (mul_div_cancel_left₀ _ hN0)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1
    ((by fun_prop : Continuous fun r : ℝ => Real.exp (-N * (t - r))).intervalIntegrable _ _)]
  have h2 : Real.exp (-N * (t - t)) / N ≤ 1 := by
    rw [sub_self, mul_zero, Real.exp_zero]
    exact (div_le_one (by linarith)).2 hN
  have h3 : 0 ≤ Real.exp (-N * (t - 0)) / N := by positivity
  linarith

/-- The candidate for the evolution of `ρ` when `ρ'` is `N ρ` plus the adjoint generator. -/
private def wea_B (κ : ProbabilityTheory.Kernel (ℝ × E d) (E d)) (ρ ρ' : Measure (E d)) (N t : ℝ) :
    Measure (E d) :=
  ENNReal.ofReal (Real.exp (-N * |t|)) • ρ +
    ((volume.withDensity (wea_dens N t)).prod ρ').bind κ

private theorem wea_fin {N : ℝ} (hN : 1 ≤ N) (t : ℝ) :
    IsFiniteMeasure (volume.withDensity (wea_dens N t)) :=
  ⟨(wea_dens_mass hN t).trans_lt ENNReal.one_lt_top⟩

private theorem wea_B_apply (κ : ProbabilityTheory.Kernel (ℝ × E d) (E d)) (ρ ρ' : Measure (E d))
    [IsFiniteMeasure ρ'] {N : ℝ} (t : ℝ) {A : Set (E d)} (hA : MeasurableSet A) :
    wea_B κ ρ ρ' N t A = ENNReal.ofReal (Real.exp (-N * |t|)) * ρ A +
      ∫⁻ r, wea_dens N t r * ∫⁻ x, κ (r, x) A ∂ρ' := by
  have hm := κ.measurable_coe hA
  rw [wea_B, add_apply, smul_apply, smul_eq_mul,
    Measure.bind_apply hA κ.aemeasurable, lintegral_prod _ hm.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (wea_dens_meas' N t) hm.lintegral_prod_right']
  rfl

private theorem wea_B_meas (κ : ProbabilityTheory.Kernel (ℝ × E d) (E d)) (ρ ρ' : Measure (E d))
    [IsFiniteMeasure ρ'] (N : ℝ) : Measurable (wea_B κ ρ ρ' N) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp_rw [wea_B_apply κ ρ ρ' _ hA]
  refine Measurable.add (by fun_prop) ?_
  exact Measurable.lintegral_prod_right'
    (f := fun z : ℝ × ℝ => wea_dens N z.1 z.2 * ∫⁻ x, κ (z.2, x) A ∂ρ')
    ((wea_dens_meas N).mul
      ((κ.measurable_coe hA).lintegral_prod_right'.comp measurable_snd))

private theorem wea_B_mass (κ : ProbabilityTheory.Kernel (ℝ × E d) (E d)) (hκ : ∀ z, κ z univ ≤ 1)
    (ρ ρ' : Measure (E d)) [IsFiniteMeasure ρ'] {N : ℝ} (hN : 1 ≤ N) (t : ℝ) :
    wea_B κ ρ ρ' N t univ ≤ ρ univ + ρ' univ := by
  rw [wea_B_apply κ ρ ρ' t .univ]
  refine add_le_add ?_ ?_
  · refine mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_))
    nlinarith [abs_nonneg t]
  · calc _ ≤ ∫⁻ r, wea_dens N t r * ρ' univ := by
          refine lintegral_mono fun r => mul_le_mul_right ?_ _
          simpa using lintegral_mono (μ := ρ') fun x => hκ (r, x)
      _ ≤ _ := by
          rw [lintegral_mul_const _ (wea_dens_meas' N t)]
          have := wea_dens_mass hN t
          rw [withDensity_apply _ .univ, Measure.restrict_univ] at this
          exact mul_le_of_le_one_left' this

/-- Integrals against the candidate. -/
private theorem wea_B_int {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (κ : ProbabilityTheory.Kernel (ℝ × E d) (E d)) (hκ : ∀ z, κ z univ ≤ 1)
    (ρ ρ' : Measure (E d)) [IsFiniteMeasure ρ] [IsFiniteMeasure ρ'] {N : ℝ} (hN : 1 ≤ N)
    {t : ℝ} (ht : 0 ≤ t) {h : E d → F} (hm : StronglyMeasurable h) {C : ℝ}
    (hC : ∀ y, ‖h y‖ ≤ C) :
    ∫ y, h y ∂wea_B κ ρ ρ' N t = Real.exp (-N * t) • ∫ y, h y ∂ρ +
      ∫ r in (0 : ℝ)..t, Real.exp (-N * (t - r)) • ∫ x, ∫ y, h y ∂κ (r, x) ∂ρ' := by
  have : ProbabilityTheory.IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, hκ⟩
  have := wea_fin hN t
  have hi : ∀ (m : Measure (E d)) [IsFiniteMeasure m], Integrable h m := fun m _ =>
    Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hC)
  have hb : ∀ z, ‖∫ y, h y ∂κ z‖ ≤ C := fun z => wea_le (hκ z) ((norm_nonneg _).trans (hC 0)) hC
  have hs : StronglyMeasurable fun z => ∫ y, h y ∂κ z := hm.integral_kernel
  have : IsFiniteMeasure (ENNReal.ofReal (Real.exp (-N * |t|)) • ρ) :=
    ρ.smul_finite ENNReal.ofReal_ne_top
  rw [wea_B, integral_add_measure (hi _) (hi _), integral_smul_measure, wea_bind κ _ hm hC,
    integral_prod _ (Integrable.of_bound hs.aestronglyMeasurable C (Eventually.of_forall hb)),
    abs_of_nonneg ht, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    integral_withDensity_eq_integral_toReal_smul (wea_dens_meas' N t),
    intervalIntegral.integral_of_le ht, ← integral_indicator measurableSet_Ioc]
  · congr 2 with r
    by_cases hr : r ∈ Ioc 0 t
    · simp [wea_dens, hr, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    · simp [wea_dens, hr]
  · refine Eventually.of_forall fun r => ?_
    by_cases hr : r ∈ Ioc 0 t <;> simp [wea_dens, hr]

end

section

variable {d : ℕ}

private theorem wea_parts {v : ℝ → ℝ} (hv : ∀ s t, IntervalIntegrable v volume s t) (b N t : ℝ) :
    ∫ r in (0 : ℝ)..t, Real.exp (-N * (t - r)) * v r =
      (b + ∫ s in (0 : ℝ)..t, v s) - Real.exp (-N * t) * b -
        N * ∫ r in (0 : ℝ)..t, Real.exp (-N * (t - r)) * (b + ∫ s in (0 : ℝ)..r, v s) := by
  have h1 : AbsolutelyContinuousOnInterval (fun r => Real.exp (-N * (t - r))) 0 t :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have h2 : AbsolutelyContinuousOnInterval (fun r => b + ∫ s in (0 : ℝ)..r, v s) 0 t :=
    (ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const).fun_add
      ((hv 0 t).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have h3 := h1.integral_mul_deriv_eq_deriv_mul h2
  have h4 : ∫ r in (0 : ℝ)..t, Real.exp (-N * (t - r)) * v r =
      ∫ r in (0 : ℝ)..t, Real.exp (-N * (t - r)) *
        deriv (fun r => b + ∫ s in (0 : ℝ)..r, v s) r := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(hv 0 t).ae_hasDerivAt_integral] with r hr hr'
    rw [((hr (uIoc_subset_uIcc hr') 0 left_mem_uIcc).const_add b).deriv]
  rw [h4, h3, ← intervalIntegral.integral_const_mul]
  simp only [(wea_exp_deriv N t _).deriv, sub_self, mul_zero, Real.exp_zero, one_mul, sub_zero,
    intervalIntegral.integral_same, add_zero, mul_assoc]

/-- The scalar equation behind the forward equation of the candidate. -/
private theorem wea_ode {v : ℝ → ℝ} (hv : ∀ s t, IntervalIntegrable v volume s t) (a b N s t : ℝ) :
    let F := fun t => Real.exp (-N * t) * a +
      ∫ r in (0 : ℝ)..t, Real.exp (-N * (t - r)) * (b + ∫ s in (0 : ℝ)..r, v s)
    F t = F s + ∫ τ in s..t, (Real.exp (-N * τ) * (b - N * a) +
      ∫ r in (0 : ℝ)..τ, Real.exp (-N * (τ - r)) * v r) := by
  intro F
  have hc : Continuous fun r => b + ∫ s in (0 : ℝ)..r, v s :=
    continuous_const.add (intervalIntegral.continuous_primitive hv 0)
  have e : F = fun t => Real.exp (-N * t) *
      (a + ∫ r in (0 : ℝ)..t, Real.exp (N * r) * (b + ∫ s in (0 : ℝ)..r, v s)) := by
    funext t
    rw [mul_add, ← intervalIntegral.integral_const_mul]
    refine congrArg _ (intervalIntegral.integral_congr fun r _ => ?_)
    simp only [← mul_assoc, ← Real.exp_add]
    ring_nf
  have hF : ∀ τ, HasDerivAt F ((b + ∫ s in (0 : ℝ)..τ, v s) - N * F τ) τ := fun τ => by
    have h1 : HasDerivAt (fun τ => Real.exp (-N * τ)) (-N * Real.exp (-N * τ)) τ :=
      ((hasDerivAt_id τ).const_mul (-N)).exp.congr_deriv (by simp [mul_comm])
    have h2 : Continuous fun r => Real.exp (N * r) * (b + ∫ s in (0 : ℝ)..r, v s) := by
      fun_prop
    have h3 := (intervalIntegral.integral_hasDerivAt_right (h2.intervalIntegrable 0 τ)
      (h2.stronglyMeasurableAtFilter _ _) h2.continuousAt).const_add a
    rw [e]
    refine (h1.mul h3).congr_deriv ?_
    have h4 : Real.exp (-N * τ) * Real.exp (N * τ) = 1 := by
      rw [← Real.exp_add]
      simp
    linear_combination (b + ∫ s in (0 : ℝ)..τ, v s) * h4
  have hG : ∀ τ, Real.exp (-N * τ) * (b - N * a) +
      ∫ r in (0 : ℝ)..τ, Real.exp (-N * (τ - r)) * v r =
        (b + ∫ s in (0 : ℝ)..τ, v s) - N * F τ := fun τ => by
    rw [wea_parts hv b N τ]
    ring
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun τ => (hF τ).continuousAt
  simp_rw [hG]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hF τ)
    ((hc.sub (hFc.const_mul N)).intervalIntegrable _ _)]
  ring

private theorem wea_pd {n m : ℕ∞ω} {f : E d → ℝ} (hf : ContDiff ℝ n f) (h : m + 1 ≤ n) (i : Fin d) :
    ContDiff ℝ m (pd i f) :=
  (hf.fderiv_right h).clm_apply contDiff_const

private theorem wea_open : IsOpen (orthant d) := by
  have : orthant d = Set.pi univ fun _ => Ioi 0 := by
    ext x
    simp [orthant]
  rw [this]
  exact isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi

private theorem wea_box_open (α β : E d) : IsOpen (box α β) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

private theorem wea_box_sub (α β : E d) : box α β ⊆ Icc α β := fun _ hx =>
  ⟨fun i => (hx i trivial).1.le, fun i => (hx i trivial).2.le⟩

private theorem wea_Icc_sub {α : E d} (hα : ∀ i, 0 < α i) (β : E d) : Icc α β ⊆ orthant d :=
  fun _ hx i => (hα i).trans_le (hx.1 i)

private theorem wea_LL {c : E d → E d} (hc : ContDiffOn ℝ 1 c (orthant d)) {α : E d}
    (hα : ∀ i, 0 < α i) (β : E d) {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ C, StronglyMeasurable ((box α β).indicator (LL c f)) ∧
      ∀ x, ‖(box α β).indicator (LL c f) x‖ ≤ C := by
  classical
  have h1 : ContinuousOn (LL c f) (orthant d) := by
    refine continuousOn_finsetSum _ fun i _ => ContinuousOn.add ?_ (ContinuousOn.mul ?_ ?_)
    · exact ((wea_pd (wea_pd (m := 1) (hf.of_le (by simp)) (n := 2) (by norm_num) i)
        (m := 0) (by simp) i).continuous.div_const 2).continuousOn
    · exact (continuous_apply i).comp_continuousOn hc.continuousOn
    · exact (wea_pd (m := 0) hf (by simp) i).continuous.continuousOn
  have h2 := h1.mono (wea_Icc_sub hα β)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h2
  refine ⟨|C|, ?_, fun x => ?_⟩
  · rw [← piecewise_eq_indicator]
    exact ((h2.mono (wea_box_sub α β)).measurable_piecewise continuousOn_const
      (wea_box_open α β).measurableSet).stronglyMeasurable
  · by_cases hx : x ∈ box α β
    · rw [indicator_of_mem hx]
      exact (hC x (wea_box_sub α β hx)).trans (le_abs_self C)
    · simp [hx]

section

variable {c : E d → E d} {p : ℝ → E d → Measure (E d)}
  {q : E d → E d → ℝ → E d → Measure (E d)}

/-- The kernels in a box, jointly in time and space. -/
private def wea_kq (K : KD d c p q) (α β : E d) : ProbabilityTheory.Kernel (ℝ × E d) (E d) :=
  ⟨fun z => q α β z.1 z.2, K.q_meas α β⟩

/-- The kernels on the orthant, jointly in time and space. -/
private def wea_kp (K : KD d c p q) : ProbabilityTheory.Kernel (ℝ × E d) (E d) :=
  ⟨fun z => p z.1 z.2, K.p_meas⟩

private theorem wea_kq_le (K : KD d c p q) {α : E d} (hα : ∀ i, 0 < α i) (β : E d) (z : ℝ × E d) :
    wea_kq K α β z univ ≤ 1 :=
  (K.q_le α β hα z.1 z.2 univ).trans (K.p_le z.1 z.2)

/-- The forward equation integrated over the starting point. -/
private theorem wea_fwd (K : KD d c p q) {α β : E d} (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i)
    (ρ : Measure (E d)) [IsFiniteMeasure ρ] {f : E d → ℝ} (hf : f ∈ SS α β) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ x, ∫ y, f y ∂q α β t x ∂ρ = (∫ x, ∫ y, f y ∂q α β s x ∂ρ) +
      ∫ r in s..t, ∫ x, ∫ y, (box α β).indicator (LL c f) y ∂q α β r x ∂ρ := by
  have hκ := wea_kq_le K hα β
  have : ProbabilityTheory.IsFiniteKernel (wea_kq K α β) := ⟨1, ENNReal.one_lt_top, hκ⟩
  obtain ⟨C, hm, hC⟩ := wea_LL K.c_smooth hα β (SS_contDiff hf)
  obtain ⟨M, hM⟩ : ∃ M, ∀ x ∈ box α β, |f x| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := α) (b := β)).exists_bound_of_continuousOn
      (SS_contDiff hf).continuous.continuousOn
    exact ⟨M, fun x hx => hM x (wea_box_sub α β hx)⟩
  have hM := SS_bound hαβ hf hM
  have hb : ∀ {h : E d → ℝ} {C : ℝ}, StronglyMeasurable h → (∀ y, ‖h y‖ ≤ C) →
      StronglyMeasurable (fun z : ℝ × E d => ∫ y, h y ∂q α β z.1 z.2) ∧
      ∀ z : ℝ × E d, ‖∫ y, h y ∂q α β z.1 z.2‖ ≤ C := fun h1 h2 =>
    ⟨h1.integral_kernel (κ := wea_kq K α β), fun z =>
      wea_le (hκ z) ((norm_nonneg _).trans (h2 0)) h2⟩
  obtain ⟨h1, h2⟩ := hb hm hC
  obtain ⟨h3, h4⟩ := hb (SS_contDiff hf).continuous.stronglyMeasurable hM
  have : IsFiniteMeasure (volume.restrict (uIoc s t)) :=
    ⟨by simp [uIoc_of_le hst]⟩
  have hi : Integrable (Function.uncurry fun r x =>
      ∫ y, (box α β).indicator (LL c f) y ∂q α β r x)
      ((volume.restrict (uIoc s t)).prod ρ) :=
    Integrable.of_bound h1.aestronglyMeasurable C (Eventually.of_forall h2)
  have hi' : ∀ s, Integrable (fun x => ∫ y, f y ∂q α β s x) ρ := fun s =>
    Integrable.of_bound (h3.comp_measurable measurable_prodMk_left).aestronglyMeasurable M
      (Eventually.of_forall fun x => h4 (s, x))
  rw [intervalIntegral_integral_swap hi, ← integral_add (hi' s)]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [q_fwd_eq K hα hαβ ((SS_contDiff hf).of_le (by simp)).contDiffOn
      (fun y hy => SS_zero hαβ hf hy) x hs hst]
    refine congrArg _ (intervalIntegral.integral_congr fun r _ => ?_)
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (K.q_supp α β r x)] with y hy
    rw [indicator_of_mem (notMem_compl_iff.1 hy)]
  · simp_rw [intervalIntegral.integral_of_le hst]
    rw [uIoc_of_le hst] at hi
    exact hi.integral_prod_right

end

end

section

variable {d : ℕ} {c : E d → E d} {p : ℝ → E d → Measure (E d)}
  {q : E d → E d → ℝ → E d → Measure (E d)}

/-- Evolution in a box of a measure whose image under the adjoint generator is known. -/
private theorem wea_box_eq (K : KD d c p q) {α β : E d} (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i)
    {ρ ρ' : Measure (E d)} [IsFiniteMeasure ρ] [IsFiniteMeasure ρ'] (h0 : ρ (box α β)ᶜ = 0)
    (h0' : ρ' (box α β)ᶜ = 0) {N : ℝ} (hN : 1 ≤ N)
    (hr : ∀ f ∈ SS α β, ∫ y, LL c f y ∂ρ = ∫ y, f y ∂ρ' - N * ∫ y, f y ∂ρ) {t : ℝ}
    (ht : 0 ≤ t) : ρ.bind (q α β t) = wea_B (wea_kq K α β) ρ ρ' N t := by
  have hκ := wea_kq_le K hα β
  have : ProbabilityTheory.IsFiniteKernel (wea_kq K α β) := ⟨1, ENNReal.one_lt_top, hκ⟩
  have hbox := (wea_box_open α β).measurableSet
  have hq : ∀ t, Measurable (q α β t) := fun t => (K.q_meas α β).comp measurable_prodMk_left
  have hA : ∀ t {A}, MeasurableSet A → ρ.bind (q α β t) A = ∫⁻ x, q α β t x A ∂ρ :=
    fun t A hA => Measure.bind_apply hA (hq t).aemeasurable
  have hdir : ∀ {m : Measure (E d)}, m (box α β)ᶜ = 0 → ∀ᵐ x ∂m, q α β 0 x = Measure.dirac x := by
    intro m hm
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hm] with x hx
    exact K.q_zero α β hα x (notMem_compl_iff.1 hx)
  have hs : ∀ t, ρ.bind (q α β t) (box α β)ᶜ = 0 := fun t => by
    rw [hA t hbox.compl]
    simp [K.q_supp]
  have hs' : ∀ t, wea_B (wea_kq K α β) ρ ρ' N t (box α β)ᶜ = 0 := fun t => by
    rw [wea_B_apply _ _ _ _ hbox.compl, h0]
    simp [wea_kq, K.q_supp]
  have hbind : ∀ t, ρ.bind (q α β t) univ ≤ ρ univ + ρ' univ := fun t => by
    rw [hA t .univ]
    refine le_add_right ?_
    exact (lintegral_mono fun x => hκ (t, x)).trans (by simp)
  have hfb : IsFiniteMeasure (ρ.bind (q α β t)) :=
    ⟨(hbind t).trans_lt (ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, measure_lt_top _ _⟩)⟩
  have hind : ∀ (m : Measure (E d)), m (box α β)ᶜ = 0 → ∀ f : E d → ℝ,
      ∫ y, LL c f y ∂m = ∫ y, (box α β).indicator (LL c f) y ∂m := fun m hm f => by
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hm] with y hy
    rw [indicator_of_mem (notMem_compl_iff.1 hy)]
  have hbd : ∀ f ∈ SS α β, ∃ M, ∀ x, ‖f x‖ ≤ M := fun f hf => by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := α) (b := β)).exists_bound_of_continuousOn
      (SS_contDiff hf).continuous.continuousOn
    exact ⟨M, SS_bound hαβ hf fun x hx => hM x (wea_box_sub α β hx)⟩
  have hbi : ∀ (m : Measure (E d)) [IsFiniteMeasure m] (t : ℝ) {h : E d → ℝ} {C : ℝ},
      StronglyMeasurable h → (∀ y, ‖h y‖ ≤ C) →
      ∫ y, h y ∂m.bind (q α β t) = ∫ x, ∫ y, h y ∂q α β t x ∂m := fun m _ t h C h1 h2 =>
    wea_bind ((wea_kq K α β).comap (fun x => (t, x)) measurable_prodMk_left) m h1 h2
  refine fwd_unique K.c_smooth hα hαβ (m := fun t => ρ.bind (q α β t))
    (B := (ρ univ + ρ' univ).toNNReal) ?_ (wea_B_meas (wea_kq K α β) ρ ρ' N) (fun t => ?_)
    (fun t => ?_) hs hs' (fun f hf s t h1 h2 => ?_) (fun f hf s t h1 h2 => ?_) ?_ t ht
  · refine Measure.measurable_of_measurable_coe _ fun A h => ?_
    simp_rw [hA _ h]
    exact ((wea_kq K α β).measurable_coe h).lintegral_prod_right'
  · rw [ENNReal.coe_toNNReal (by finiteness)]
    exact hbind t
  · rw [ENNReal.coe_toNNReal (by finiteness)]
    exact wea_B_mass _ hκ ρ ρ' hN t
  · obtain ⟨C, hm, hC⟩ := wea_LL K.c_smooth hα β (SS_contDiff hf)
    obtain ⟨M, hM⟩ := hbd f hf
    simp_rw [hind _ (hs _), hbi ρ _ hm hC,
      hbi ρ _ (SS_contDiff hf).continuous.stronglyMeasurable hM]
    exact wea_fwd K hα hαβ ρ hf h1 h2
  · obtain ⟨C, hm, hC⟩ := wea_LL K.c_smooth hα β (SS_contDiff hf)
    obtain ⟨M, hM⟩ := hbd f hf
    have hm' := (SS_contDiff hf).continuous.stronglyMeasurable
    let v := fun r => ∫ x, ∫ y, (box α β).indicator (LL c f) y ∂q α β r x ∂ρ'
    have hv : ∀ s t, IntervalIntegrable v volume s t := fun s t => by
      have := hm.integral_kernel (κ := wea_kq K α β)
      refine (intervalIntegrable_const (c := C * ρ'.real univ)).mono_fun
        this.integral_prod_right'.aestronglyMeasurable
        (Eventually.of_forall fun r => ?_)
      refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun x =>
        wea_le (hκ (r, x)) ((norm_nonneg _).trans (hC 0)) hC)).trans (le_abs_self _)
    have hu : ∀ r, 0 ≤ r → ∫ x, ∫ y, f y ∂q α β r x ∂ρ' =
        (∫ y, f y ∂ρ') + ∫ s in (0 : ℝ)..r, v s := fun r hr => by
      rw [wea_fwd K hα hαβ ρ' hf le_rfl hr]
      congr 1
      refine integral_congr_ae ((hdir h0').mono fun x hx => ?_)
      simp only [hx, integral_dirac]
    have key := wea_ode hv (∫ y, f y ∂ρ) (∫ y, f y ∂ρ') N s t
    have e : ∀ τ, 0 ≤ τ → ∫ y, f y ∂wea_B (wea_kq K α β) ρ ρ' N τ = Real.exp (-N * τ) *
        (∫ y, f y ∂ρ) + ∫ r in (0 : ℝ)..τ, Real.exp (-N * (τ - r)) *
          ((∫ y, f y ∂ρ') + ∫ s in (0 : ℝ)..r, v s) := fun τ hτ => by
      rw [wea_B_int _ hκ ρ ρ' hN hτ hm' hM]
      refine congrArg _ (intervalIntegral.integral_congr fun r hr => ?_)
      rw [uIcc_of_le hτ] at hr
      simp only [smul_eq_mul, ← hu r hr.1]
      rfl
    rw [e t (h1.trans h2), e s h1]
    refine key.trans (congrArg _ (intervalIntegral.integral_congr fun τ hτ => ?_))
    rw [uIcc_of_le h2] at hτ
    rw [hind _ (hs' τ), wea_B_int _ hκ ρ ρ' hN (h1.trans hτ.1) hm hC, ← hind ρ h0, hr f hf]
    rfl
  · refine Measure.ext fun A h => ?_
    rw [hA 0 h, wea_B_apply _ _ _ _ h, lintegral_congr_ae ((hdir h0).mono fun x hx => by rw [hx])]
    simp [wea_dens, Measure.dirac_apply' _ h, lintegral_indicator_one h]

end

section

variable {d : ℕ} {c : E d → E d} {p : ℝ → E d → Measure (E d)}
  {q : E d → E d → ℝ → E d → Measure (E d)}

private theorem wea_lo_pos (d n : ℕ) (i : Fin d) : 0 < lo d n i := by
  unfold lo
  positivity

private theorem wea_box_mono (d : ℕ) {n m : ℕ} (h : n ≤ m) :
    box (lo d n) (hi d n) ⊆ box (lo d m) (hi d m) := fun x hx i _ =>
  ⟨(pow_le_pow_of_le_one (by norm_num) (by norm_num) h).trans_lt (hx i trivial).1,
    (hx i trivial).2.trans_le (pow_le_pow_right₀ (by norm_num) h)⟩

/-- Evolution on the orthant, by exhaustion with boxes. -/
private theorem wea_orth_eq (K : KD d c p q) {ρ ρ' : Measure (E d)} [IsFiniteMeasure ρ]
    [IsFiniteMeasure ρ'] (h0 : ρ (orthant d)ᶜ = 0) (h0' : ρ' (orthant d)ᶜ = 0) {N : ℝ}
    (hN : 1 ≤ N) (hb : ∀ᶠ n in atTop, ρ (box (lo d n) (hi d n))ᶜ = 0 ∧
      ρ' (box (lo d n) (hi d n))ᶜ = 0 ∧ ∀ f ∈ SS (lo d n) (hi d n),
        ∫ y, LL c f y ∂ρ = ∫ y, f y ∂ρ' - N * ∫ y, f y ∂ρ) {t : ℝ} (ht : 0 ≤ t) :
    ρ.bind (p t) = wea_B (wea_kp K) ρ ρ' N t := by
  refine Measure.ext fun A hA => ?_
  have hmon : ∀ t x, Monotone fun n => q (lo d n) (hi d n) t x A := fun t x n m h =>
    K.q_mono _ _ _ _ (wea_lo_pos d m) (wea_box_mono d h) t x A
  have hlim : ∀ {m : Measure (E d)}, m (orthant d)ᶜ = 0 → ∀ t,
      Tendsto (fun n => ∫⁻ x, q (lo d n) (hi d n) t x A ∂m) atTop (𝓝 (∫⁻ x, p t x A ∂m)) := by
    intro m hm t
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_)
      (Eventually.of_forall (hmon t)) ?_
    · exact (((wea_kq K (lo d n) (hi d n)).measurable_coe hA).comp
        measurable_prodMk_left).aemeasurable
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hm] with x hx
      exact K.q_exh t x (notMem_compl_iff.1 hx) A hA
  have h1 : Tendsto (fun n => ρ.bind (q (lo d n) (hi d n) t) A) atTop (𝓝 (ρ.bind (p t) A)) := by
    have h2 : Measurable (p t) := K.p_meas.comp measurable_prodMk_left
    have h3 : ∀ n, Measurable (q (lo d n) (hi d n) t) := fun n =>
      (K.q_meas _ _).comp measurable_prodMk_left
    simp_rw [Measure.bind_apply hA h2.aemeasurable,
      fun n => Measure.bind_apply hA (h3 n).aemeasurable (m := ρ)]
    exact hlim h0 t
  have h2 : Tendsto (fun n => wea_B (wea_kq K (lo d n) (hi d n)) ρ ρ' N t A) atTop
      (𝓝 (wea_B (wea_kp K) ρ ρ' N t A)) := by
    simp_rw [wea_B_apply _ ρ ρ' t hA]
    refine tendsto_const_nhds.add (lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_)
      (Eventually.of_forall fun r n m h => ?_) (Eventually.of_forall fun r => ?_))
    · exact ((wea_dens_meas' N t).mul
        ((wea_kq K (lo d n) (hi d n)).measurable_coe hA).lintegral_prod_right').aemeasurable
    · exact mul_le_mul_right (lintegral_mono fun x => hmon r x h) _
    · refine ENNReal.Tendsto.const_mul (hlim h0' r) (Or.inr ?_)
      by_cases hr : r ∈ Ioc 0 t <;> simp [wea_dens, hr]
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [hb, eventually_gt_atTop 0] with n ⟨h3, h4, h5⟩ hn
  rw [wea_box_eq K (wea_lo_pos d n) (fun i => ?_) h3 h4 hN h5 ht]
  exact (pow_lt_one₀ (by norm_num) (by norm_num) hn.ne').trans
    (one_lt_pow₀ (by norm_num) hn.ne')

private theorem wea_ext_meas (g : orthant d →ᵇ ℂ) : StronglyMeasurable (ext g) := by
  have h : ext g = Function.extend Subtype.val g 0 := by
    funext x
    by_cases hx : x ∈ orthant d
    · rw [ext, dite_eq_left hx]
      exact (Subtype.val_injective.extend_apply g 0 ⟨x, hx⟩).symm
    · rw [ext, dite_eq_right hx, Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => hx (hy ▸ y.2)]
      rfl
  rw [h]
  exact ((MeasurableEmbedding.subtype_coe wea_open.measurableSet).measurable_extend
    g.continuous.measurable measurable_zero).stronglyMeasurable

private theorem wea_ext_le (g : orthant d →ᵇ ℂ) (x : E d) : ‖ext g x‖ ≤ ‖g‖ := by
  by_cases hx : x ∈ orthant d
  · rw [ext, dite_eq_left hx]
    exact g.norm_coe_le_norm _
  · simp [ext, hx]

/-- An eigenfunction tested against a density and its image under the adjoint generator. -/
private theorem wea_eig (K : KD d c p q) {g : orthant d →ᵇ ℂ} {ν : ℂ}
    (hg : ∀ t : ℝ, 0 ≤ t → ∀ x, ∫ y, g y ∂pX p t x = Complex.exp (ν * t) * g x)
    {ρ ρ' : Measure (E d)} [IsFiniteMeasure ρ]
    [IsFiniteMeasure ρ'] (h0 : ρ (orthant d)ᶜ = 0) (h0' : ρ' (orthant d)ᶜ = 0) {N : ℝ}
    (hN : 1 ≤ N) (hb : ∀ᶠ n in atTop, ρ (box (lo d n) (hi d n))ᶜ = 0 ∧
      ρ' (box (lo d n) (hi d n))ᶜ = 0 ∧ ∀ f ∈ SS (lo d n) (hi d n),
        ∫ y, LL c f y ∂ρ = ∫ y, f y ∂ρ' - N * ∫ y, f y ∂ρ) :
    (ν + N) * ∫ y, ext g y ∂ρ = ∫ y, ext g y ∂ρ' := by
  have hκ : ∀ z, wea_kp K z univ ≤ 1 := fun z => K.p_le z.1 z.2
  have : ProbabilityTheory.IsFiniteKernel (wea_kp K) := ⟨1, ENNReal.one_lt_top, hκ⟩
  have he : ∀ {m : Measure (E d)}, m (orthant d)ᶜ = 0 → ∀ t : ℝ, 0 ≤ t →
      ∫ x, ∫ y, ext g y ∂p t x ∂m = Complex.exp (ν * t) * ∫ x, ext g x ∂m := by
    intro m hm t ht
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hm] with x hx
    have hx := notMem_compl_iff.1 hx
    have h1 := hg t ht ⟨x, hx⟩
    have h2 : ∀ y : orthant d, g y = ext g y := fun y => by rw [ext, dite_eq_left y.2]
    simp_rw [h2] at h1
    rw [pX, integral_subtype_comap wea_open.measurableSet, Measure.restrict_eq_self_of_ae_mem] at h1
    · exact h1
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (K.p_supp t x)] with y hy
      exact notMem_compl_iff.1 hy
  set A := ∫ y, ext g y ∂ρ
  set B := ∫ y, ext g y ∂ρ'
  have hz : ∀ t : ℝ, 0 ≤ t → Complex.exp ((ν + N) * t) * A =
      A + (∫ r in (0 : ℝ)..t, Complex.exp ((ν + N) * r)) * B := fun t ht => by
    have h1 := congrArg (fun m => ∫ y, ext g y ∂m) (wea_orth_eq K h0 h0' hN hb ht)
    rw [wea_B_int _ hκ ρ ρ' hN ht (wea_ext_meas g) (wea_ext_le g)] at h1
    have h2 := wea_bind ((wea_kp K).comap (fun x => (t, x)) measurable_prodMk_left) ρ
      (wea_ext_meas g) (wea_ext_le g)
    have h3 := (h2.trans (he h0 t ht)).symm.trans h1
    have h4 : ∫ r in (0 : ℝ)..t, Real.exp (-N * (t - r)) • ∫ x, ∫ y, ext g y ∂wea_kp K (r, x) ∂ρ' =
        Complex.exp (-N * t) * ((∫ r in (0 : ℝ)..t, Complex.exp ((ν + N) * r)) * B) := by
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le ht] at hr
      have := he h0' r hr.1
      rw [show ∫ x, ∫ y, ext g y ∂wea_kp K (r, x) ∂ρ' =
          Complex.exp (ν * r) * B from this, Complex.real_smul,
        ← mul_assoc, ← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      push_cast
      ring_nf
    rw [h4, Complex.real_smul, Complex.ofReal_exp] at h3
    have h5 : Complex.exp ((ν + N) * t) = Complex.exp (N * t) * Complex.exp (ν * t) := by
      rw [← Complex.exp_add]
      ring_nf
    have h6 : Complex.exp (N * t) * Complex.exp (-N * t) = 1 := by
      rw [← Complex.exp_add]
      simp
    push_cast at h3
    rw [h5, mul_assoc, h3]
    linear_combination (A + (∫ r in (0 : ℝ)..t, Complex.exp ((ν + N) * r)) * B) * h6
  have h1 : HasDerivWithinAt (fun t : ℝ => Complex.exp ((ν + N) * t) * A) ((ν + N) * A)
      (Ici 0) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (ν + N)).cexp.mul_const A)
    exact (this.congr_deriv (by simp)).hasDerivWithinAt
  have hc : Continuous fun r : ℝ => Complex.exp ((ν + N) * r) := by fun_prop
  have h2 : HasDerivWithinAt (fun t : ℝ => A + (∫ r in (0 : ℝ)..t, Complex.exp ((ν + N) * r)) * B)
      B (Ici 0) 0 := by
    have := ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).mul_const B).const_add A
    exact (this.congr_deriv (by simp)).hasDerivWithinAt
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1
    (h2.congr (fun t ht => hz t ht) (hz 0 le_rfl))

end

section

variable {d : ℕ} {c : E d → E d}

/-- The adjoint of the generator. -/
private def wea_adj (c : E d → E d) (Z : E d → ℝ) (x : E d) : ℝ :=
  ∑ i, (pd i (pd i Z) x / 2 - pd i (fun y => c y i * Z y) x)

/-- Test functions of class `C²` with compact support in the orthant. -/
private def wea_reg (Z : E d → ℝ) : Prop :=
  ContDiff ℝ 2 Z ∧ HasCompactSupport Z ∧ tsupport Z ⊆ orthant d

private theorem wea_reg_mul (hc : ContDiffOn ℝ 1 c (orthant d)) {Z : E d → ℝ} (hZ : wea_reg Z)
    (i : Fin d) : ContDiff ℝ 1 (fun y => c y i * Z y) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ tsupport Z
  · have h1 := hc.contDiffAt (wea_open.mem_nhds (hZ.2.2 hx))
    exact (contDiffAt_pi.1 h1 i).mul (hZ.1.of_le (by norm_num)).contDiffAt
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    simp [hy]

private theorem wea_reg_lin (hc : ContDiffOn ℝ 1 c (orthant d)) {Z Y : E d → ℝ} (hZ : wea_reg Z)
    (hY : wea_reg Y) (a : ℝ) : wea_reg (fun x => Z x + a * Y x) ∧
      ∀ x, wea_adj c (fun x => Z x + a * Y x) x = wea_adj c Z x + a * wea_adj c Y x := by
  have h1 : tsupport (fun x => Z x + a * Y x) ⊆ tsupport Z ∪ tsupport Y :=
    closure_minimal (fun x hx => by
      by_contra h
      rw [mem_union, not_or] at h
      exact hx (by simp [image_eq_zero_of_notMem_tsupport h.1,
        image_eq_zero_of_notMem_tsupport h.2]))
      ((isClosed_tsupport _).union (isClosed_tsupport _))
  refine ⟨⟨hZ.1.add (contDiff_const.mul hY.1),
    (IsCompact.union hZ.2.1 hY.2.1).of_isClosed_subset (isClosed_tsupport _) h1,
    h1.trans (union_subset hZ.2.2 hY.2.2)⟩, fun x => ?_⟩
  have hl : ∀ {f g : E d → ℝ}, ContDiff ℝ 1 f → ContDiff ℝ 1 g → ∀ i,
      pd i (fun x => f x + a * g x) = fun x => pd i f x + a * pd i g x := fun hf hg i => by
    funext x
    have h1 := (hf.differentiable (by simp) x).hasFDerivAt
    have h2 := (hg.differentiable (by simp) x).hasFDerivAt
    simp [pd, (h1.fun_add (h2.const_mul a)).fderiv]
  unfold wea_adj
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : (fun y => c y i * (Z y + a * Y y)) = fun y => c y i * Z y + a * (c y i * Y y) := by
    funext y
    ring
  rw [hl (hZ.1.of_le (by norm_num)) (hY.1.of_le (by norm_num)) i,
    hl (wea_pd hZ.1 (by norm_num) i) (wea_pd hY.1 (by norm_num) i) i, h2,
    hl (wea_reg_mul hc hZ i) (wea_reg_mul hc hY i) i]
  ring

private theorem wea_adj_cont (hc : ContDiffOn ℝ 1 c (orthant d)) {Z : E d → ℝ} (hZ : wea_reg Z) :
    Continuous (wea_adj c Z) :=
  continuous_finsetSum _ fun i _ =>
    ((wea_pd (m := 0) (wea_pd (m := 1) hZ.1 (by norm_num) i) (by simp) i).continuous.div_const
      2).sub (wea_pd (m := 0) (wea_reg_mul hc hZ i) (by simp) i).continuous

private theorem wea_adj_zero {Z : E d → ℝ} {x : E d} (hx : x ∉ tsupport Z) : wea_adj c Z x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : pd i (pd i Z) x = 0 := by
    rw [pd, fderiv_of_notMem_tsupport ℝ (f := pd i Z) fun h =>
      hx (tsupport_fderiv_apply_subset ℝ _ h)]
    rfl
  have h2 : pd i (fun y => c y i * Z y) x = 0 := by
    rw [pd, fderiv_of_notMem_tsupport ℝ fun h => hx (tsupport_mul_subset_right h)]
    rfl
  simp [h1, h2]

private theorem wea_ibp {u v : E d → ℝ} (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u)
    (hv : ContDiff ℝ 1 v) (i : Fin d) : ∫ x, u x * pd i v x = -∫ x, pd i u x * v x := by
  have h1 := (wea_pd (m := 0) hu (by simp) i).continuous
  have h2 := (wea_pd (m := 0) hv (by simp) i).continuous
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
    (fun x _ => hu.differentiable (by simp) x) (fun x _ => hv.differentiable (by simp) x)
  · exact (h1.mul hv.continuous).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ _).mul_right
  · exact (hu.continuous.mul h2).integrable_of_hasCompactSupport hs.mul_right
  · exact (hu.continuous.mul hv.continuous).integrable_of_hasCompactSupport hs.mul_right

/-- Integration by parts against the generator. -/
private theorem wea_adj_int (hc : ContDiffOn ℝ 1 c (orthant d)) {Z f : E d → ℝ} (hZ : wea_reg Z)
    (hf : ContDiff ℝ ∞ f) : ∫ x, Z x * LL c f x = ∫ x, wea_adj c Z x * f x := by
  have hZ1 : ContDiff ℝ 1 Z := hZ.1.of_le (by norm_num)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hf2 := fun i => wea_pd (m := 1) (hf.of_le (by simp) (m := 2)) (by norm_num) i
  have hZ2 := fun i => wea_pd (m := 1) hZ.1 (by norm_num) i
  have hs2 := fun i => hZ.2.1.fderiv_apply ℝ (Pi.single i (1 : ℝ))
  have hcs : ∀ i, HasCompactSupport fun y => c y i * Z y := fun i => hZ.2.1.mul_left
  have hI : ∀ {u v : E d → ℝ}, Continuous u → HasCompactSupport u → Continuous v →
      Integrable fun x => u x * v x := fun hu hs hv =>
    (hu.mul hv).integrable_of_hasCompactSupport hs.mul_right
  have hd := fun (v : E d → ℝ) (hv : ContDiff ℝ 1 v) i =>
    (wea_pd (m := 0) hv (by simp) i).continuous
  have e1 : ∀ x, Z x * LL c f x =
      ∑ i, (Z x * pd i (pd i f) x / 2 + c x i * Z x * pd i f x) := fun x => by
    rw [LL, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∀ x, wea_adj c Z x * f x = ∑ i, (pd i (pd i Z) x * f x / 2 -
      pd i (fun y => c y i * Z y) x * f x) := fun x => by
    rw [wea_adj, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e1, e2]
  have a1 := fun i => (hI hZ1.continuous hZ.2.1 (hd _ (hf2 i) i)).div_const 2
  have a2 := fun i => hI (wea_reg_mul hc hZ i).continuous (hcs i) (hd _ hf1 i)
  have a3 := fun i => (hI (hd _ (hZ2 i) i) ((hs2 i).fderiv_apply ℝ _) hf1.continuous).div_const 2
  have a4 := fun i => hI (hd _ (wea_reg_mul hc hZ i) i) ((hcs i).fderiv_apply ℝ _) hf1.continuous
  have b1 : ∀ i, Integrable fun x => Z x * pd i (pd i f) x / 2 + c x i * Z x * pd i f x :=
    fun i => (a1 i).add (a2 i)
  have b2 : ∀ i, Integrable fun x => pd i (pd i Z) x * f x / 2 -
      pd i (fun y => c y i * Z y) x * f x := fun i => (a3 i).sub (a4 i)
  rw [integral_finsetSum _ fun i _ => b1 i, integral_finsetSum _ fun i _ => b2 i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add (a1 i) (a2 i), integral_sub (a3 i) (a4 i), integral_div, integral_div,
    wea_ibp hZ1 hZ.2.1 (hf2 i) i, wea_ibp (hZ2 i) (hs2 i) hf1 i,
    wea_ibp (wea_reg_mul hc hZ i) (hcs i) hf1 i]
  ring

private theorem wea_dens_int {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Z : E d → ℝ}
    (hZ : Continuous Z) (h0 : ∀ x, 0 ≤ Z x) (h : E d → F) :
    ∫ x, h x ∂volume.withDensity (fun x => ENNReal.ofReal (Z x)) = ∫ x, Z x • h x := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (h0 _)]

private theorem wea_dens_supp {Z : E d → ℝ} {A : Set (E d)} (hA : MeasurableSet A)
    (h : ∀ x ∉ A, Z x = 0) : volume.withDensity (fun x => ENNReal.ofReal (Z x)) Aᶜ = 0 := by
  rw [withDensity_apply _ hA.compl]
  exact setLIntegral_eq_zero hA.compl fun x hx => by simp [h x hx]

/-- Compact subsets of the orthant lie in the boxes of the exhaustion. -/
private theorem wea_exh {A : Set (E d)} (hA : IsCompact A) (h : A ⊆ orthant d) :
    ∀ᶠ n in atTop, A ⊆ box (lo d n) (hi d n) := by
  have hc : A ⊆ ⋃ n, box (lo d n) (hi d n) := fun x hx => by
    have h1 : ∀ᶠ n : ℕ in atTop, ∀ i, (1 / 2 : ℝ) ^ n < x i ∧ x i < 2 ^ n :=
      eventually_all.2 fun i => ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num)).eventually_lt_const (h hx i)).and
        ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).eventually_gt_atTop _)
    obtain ⟨n, hn⟩ := h1.exists
    exact mem_iUnion.2 ⟨n, fun i _ => hn i⟩
  obtain ⟨n, hn⟩ := hA.elim_directed_cover _ (fun n => wea_box_open _ _) hc
    (directed_of_isDirected_le fun n m h => wea_box_mono d h)
  filter_upwards [eventually_ge_atTop n] with m hm using hn.trans (wea_box_mono d hm)

/-- The weak equation for densities that are supersolutions up to a constant. -/
private theorem wea_good {p : ℝ → E d → Measure (E d)} {q : E d → E d → ℝ → E d → Measure (E d)}
    (K : KD d c p q) {g : orthant d →ᵇ ℂ} {ν : ℂ}
    (hg : ∀ t : ℝ, 0 ≤ t → ∀ x, ∫ y, g y ∂pX p t x = Complex.exp (ν * t) * g x)
    {Z : E d → ℝ} (hZ : wea_reg Z) (h0 : ∀ x, 0 ≤ Z x) {N : ℝ} (hN : 1 ≤ N)
    (h1 : ∀ x, 0 ≤ wea_adj c Z x + N * Z x) :
    ∫ x, wea_adj c Z x • ext g x = ν * ∫ x, Z x • ext g x := by
  have hZc := hZ.1.continuous
  have hac := wea_adj_cont K.c_smooth hZ
  have hWc : Continuous fun x => wea_adj c Z x + N * Z x := by fun_prop
  have hz : ∀ x ∉ tsupport Z, Z x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hz' : ∀ x ∉ tsupport Z, wea_adj c Z x + N * Z x = 0 := fun x hx => by
    simp [hz x hx, wea_adj_zero hx]
  have hI : ∀ {u : E d → ℝ}, Continuous u → (∀ x ∉ tsupport Z, u x = 0) → Integrable u :=
    fun hu h => hu.integrable_of_hasCompactSupport (HasCompactSupport.intro hZ.2.1 h)
  have f1 := isFiniteMeasure_withDensity_ofReal (hI hZc hz).2
  have f2 := isFiniteMeasure_withDensity_ofReal (hI hWc hz').2
  have h2 := wea_eig K hg (wea_dens_supp wea_open.measurableSet fun x hx => hz x (hx <| hZ.2.2 ·))
    (wea_dens_supp wea_open.measurableSet fun x hx => hz' x (hx <| hZ.2.2 ·)) hN ?_
  · rw [wea_dens_int hZc h0, wea_dens_int hWc h1] at h2
    have hG : ∀ {u : E d → ℝ}, Integrable u → Integrable fun x => u x • ext g x := fun hu =>
      hu.smul_bdd ‖g‖ (wea_ext_meas g).aestronglyMeasurable (Eventually.of_forall (wea_ext_le g))
    simp_rw [add_smul, mul_smul] at h2
    have hG' : Integrable fun x => N • Z x • ext g x := (hG (hI hZc hz)).smul N
    rw [integral_add (hG (hI hac fun x hx => wea_adj_zero hx)) hG', integral_smul,
      Complex.real_smul] at h2
    linear_combination -h2
  · filter_upwards [wea_exh hZ.2.1 hZ.2.2] with n hn
    have hb := (wea_box_open (lo d n) (hi d n)).measurableSet
    refine ⟨wea_dens_supp hb fun x hx => hz x (hx <| hn ·),
      wea_dens_supp hb fun x hx => hz' x (hx <| hn ·), fun f hf => ?_⟩
    have hf := SS_contDiff hf
    rw [wea_dens_int hZc h0, wea_dens_int hWc h1, wea_dens_int hZc h0]
    simp_rw [smul_eq_mul]
    have hJ : ∀ {u : E d → ℝ}, Continuous u → (∀ x ∉ tsupport Z, u x = 0) →
        Integrable fun x => u x * f x := fun hu h =>
      hI (hu.mul hf.continuous) fun x hx => by simp [h x hx]
    simp_rw [add_mul, mul_assoc]
    rw [wea_adj_int K.c_smooth hZ hf, integral_add (hJ hac fun x hx => wea_adj_zero hx)
      ((hJ hZc hz).const_mul N), integral_const_mul]
    ring

end

section

variable {d : ℕ}

private theorem wea_pos_deriv (n : ℕ) (u : ℝ) :
    HasDerivAt (fun u : ℝ => max 0 u ^ (n + 2)) ((n + 2) * max 0 u ^ (n + 1)) u := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · rw [max_eq_left h.le, zero_pow (by simp), mul_zero]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds h] with v hv
    simp [max_eq_left hv.le]
  · rw [max_self, zero_pow (by simp), mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsBigO.trans_isLittleO ?_ (Asymptotics.isLittleO_pow_id (n := n + 2)
      (by simp))
    refine Asymptotics.isBigO_of_le _ fun v => ?_
    simp only [zero_add, max_self, ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      not_false_eq_true, zero_pow, sub_zero, smul_zero, norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le (norm_nonneg _) (le_abs_self v)
  · rw [max_eq_right h.le]
    refine ((hasDerivAt_pow (n + 2) u).congr_deriv (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds h] with v hv
    rw [max_eq_right hv.le]

private theorem wea_pos_smooth (n : ℕ) : ContDiff ℝ n fun u : ℝ => max 0 u ^ (n + 1) := by
  induction n with
  | zero => exact contDiff_zero.2 (by fun_prop)
  | succ n ih =>
    push_cast
    refine contDiff_succ_iff_deriv.2
      ⟨fun u => (wea_pos_deriv n u).differentiableAt, by simp, ?_⟩
    rw [funext fun u => (wea_pos_deriv n u).deriv]
    exact contDiff_const.mul ih

private theorem wea_pd_pos (n : ℕ) {w : E d → ℝ} {x : E d} (hw : DifferentiableAt ℝ w x)
    (i : Fin d) :
    pd i (fun x => max 0 (w x) ^ (n + 2)) x = max 0 (w x) ^ (n + 1) * ((n + 2) * pd i w x) := by
  have := ((wea_pos_deriv n (w x)).comp_hasFDerivAt x hw.hasFDerivAt).fderiv
  rw [pd, show (fun x => max 0 (w x) ^ (n + 2)) = (fun u : ℝ => max 0 u ^ (n + 2)) ∘ w from rfl,
    this, pd]
  simp
  ring

private theorem wea_pd_mul {f g : E d → ℝ} {x : E d} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin d) :
    pd i (fun x => f x * g x) x = pd i f x * g x + f x * pd i g x := by
  simp [pd, fderiv_fun_mul hf hg]
  ring

/-- A test function that is positive at a given point and a supersolution up to a constant. -/
private theorem wea_bump {c : E d → E d} (hc : ContDiffOn ℝ 1 c (orthant d)) {z : E d}
    (hz : z ∈ orthant d) : ∃ (S : E d → ℝ) (N : ℝ), wea_reg S ∧ (∀ x, 0 ≤ S x) ∧ 1 ≤ N ∧
      (∀ x, 0 ≤ wea_adj c S x + N * S x) ∧ 0 < S z := by
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (wea_open.mem_nhds hz)
  let w : E d → ℝ := fun x => r ^ 2 - ∑ j, (x j - z j) ^ 2
  let S : E d → ℝ := fun x => max 0 (w x) ^ 3
  have hw : ContDiff ℝ 2 w := by fun_prop
  have hwd := hw.differentiable (by norm_num)
  have hpw : ∀ i x, pd i w x = -2 * (x i - z i) := fun i x => by
    have h1 : HasFDerivAt w (-∑ j, (2 * (x j - z j)) •
        (ContinuousLinearMap.proj j : E d →L[ℝ] ℝ)) x := by
      refine (HasFDerivAt.fun_sum fun j _ => ?_).const_sub (r ^ 2)
      have := ((hasFDerivAt_apply (𝕜 := ℝ) j x).sub_const (z j)).pow 2
      simpa using this
    rw [pd, h1.fderiv]
    simp [sum_apply, Pi.single_apply]
  have hS0 : ∀ x, x ∉ Metric.closedBall z r → S x = 0 := fun x hx => by
    have h1 : w x ≤ 0 := by
      by_contra h
      refine hx (Metric.mem_closedBall.2 ((dist_pi_le_iff hr.le).2 fun j => ?_))
      have h2 : (x j - z j) ^ 2 ≤ ∑ j, (x j - z j) ^ 2 :=
        Finset.single_le_sum (f := fun j => (x j - z j) ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ j)
      rw [Real.dist_eq]
      exact abs_le_of_sq_le_sq (by linarith [not_le.1 h]) hr.le
    simp [S, max_eq_left h1]
  have hS : tsupport S ⊆ Metric.closedBall z r :=
    closure_minimal (fun x hx => by_contra fun h => hx (hS0 x h)) Metric.isClosed_closedBall
  have hreg : wea_reg S := ⟨(wea_pos_smooth 2).comp hw,
    (isCompact_closedBall z r).of_isClosed_subset (isClosed_tsupport _) hS, hS.trans hb⟩
  have hci : ∀ i, ContDiffOn ℝ 1 (fun y => c y i) (orthant d) := contDiffOn_pi.1 hc
  obtain ⟨C1, hC1⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn
    (f := fun x => ∑ i, pd i (fun y => c y i) x) (continuousOn_finsetSum _ fun i _ =>
      (((hci i).continuousOn_fderiv_of_isOpen wea_open le_rfl).clm_apply
        continuousOn_const).mono hb)
  obtain ⟨C2, hC2⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn
    (f := fun x => ∑ i, c x i * (x i - z i)) (continuousOn_finsetSum _ fun i _ =>
      ((hci i).continuousOn.mono hb).mul (by fun_prop))
  have h01 := (norm_nonneg _).trans (hC1 z (Metric.mem_closedBall_self hr.le))
  let k : ℝ := 12 + 3 * d + 6 * C2
  refine ⟨S, C1 + k ^ 2 / (48 * r ^ 2) + 1, hreg, fun x => by positivity, ?_, fun x => ?_, ?_⟩
  · have : 0 ≤ k ^ 2 / (48 * r ^ 2) := by positivity
    linarith
  · by_cases hx : x ∈ Metric.closedBall z r
    · have h1 := abs_le.1 (hC1 x hx)
      have h2 := abs_le.1 (hC2 x hx)
      have hp1 : ∀ i, pd i S = fun x => max 0 (w x) ^ 2 * (-6 * (x i - z i)) := fun i => by
        funext x
        rw [wea_pd_pos 1 (hwd x), hpw]
        push_cast
        ring
      have hp2 : ∀ i, pd i (pd i S) x =
          max 0 (w x) * (24 * (x i - z i) ^ 2) - 6 * max 0 (w x) ^ 2 := fun i => by
        have h3 : pd i (fun x : E d => -6 * (x i - z i)) x = -6 := by
          have := ((hasFDerivAt_apply (𝕜 := ℝ) i x).sub_const (z i)).const_mul (-6)
          rw [pd, this.fderiv]
          simp
        have h4 : DifferentiableAt ℝ (fun x => max 0 (w x) ^ 2) x :=
          (wea_pos_deriv 0 (w x)).differentiableAt.comp x (hwd x)
        rw [hp1, wea_pd_mul h4 (by fun_prop), wea_pd_pos 0 (hwd x), hpw, h3]
        push_cast
        ring
      have hp3 : ∀ i, pd i (fun y => c y i * S y) x = pd i (fun y => c y i) x * S x +
          c x i * pd i S x := fun i =>
        wea_pd_mul (((hci i).contDiffAt (wea_open.mem_nhds (hb hx))).differentiableAt (by simp))
          (hreg.1.differentiable (by norm_num) x) i
      set m := max 0 (w x) with hm
      have hm0 : 0 ≤ m := le_max_left _ _
      have hmw : m * w x = m ^ 2 := by
        rcases le_total (w x) 0 with h | h
        · simp [hm, max_eq_left h]
        · rw [hm, max_eq_right h, sq]
      have e : wea_adj c S x = 12 * m * ∑ i, (x i - z i) ^ 2 - 3 * d * m ^ 2 -
          m ^ 3 * ∑ i, pd i (fun y => c y i) x + 6 * m ^ 2 * ∑ i, c x i * (x i - z i) := by
        have : ∀ i, pd i (pd i S) x / 2 - pd i (fun y => c y i * S y) x =
            12 * m * (x i - z i) ^ 2 - 3 * m ^ 2 - m ^ 3 * pd i (fun y => c y i) x +
              6 * m ^ 2 * (c x i * (x i - z i)) := fun i => by
          rw [hp2, hp3, hp1]
          simp only [S, ← hm]
          ring
        simp_rw [wea_adj, this]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have hQ : ∑ i, (x i - z i) ^ 2 = r ^ 2 - w x := by simp [w]
      have hk : 0 ≤ 12 * m * (r - k * m / (24 * r)) ^ 2 := by positivity
      have hk' : 12 * m * (r - k * m / (24 * r)) ^ 2 =
          12 * m * r ^ 2 - k * m ^ 2 + k ^ 2 / (48 * r ^ 2) * m ^ 3 := by
        field_simp
        ring
      rw [e, hQ]
      have hS' : S x = m ^ 3 := rfl
      rw [hS']
      have h5 : 0 ≤ m ^ 3 * (C1 - ∑ i, pd i (fun y => c y i) x) :=
        mul_nonneg (by positivity) (by linarith)
      have h6 : 0 ≤ 6 * m ^ 2 * (C2 + ∑ i, c x i * (x i - z i)) :=
        mul_nonneg (by positivity) (by linarith)
      have h7 : 0 ≤ m ^ 3 := by positivity
      simp only [k] at hk hk'
      simp only [k]
      linear_combination hk + h5 + h6 + h7 + hk' + 12 * hmw
    · rw [wea_adj_zero fun h => hx (hS h), hS0 x hx]
      simp
  · have : w z = r ^ 2 := by simp [w]
    simp only [S, this]
    positivity

/-- The same with positivity on a compact set. -/
private theorem wea_super {c : E d → E d} (hc : ContDiffOn ℝ 1 c (orthant d)) {A : Set (E d)}
    (hA : IsCompact A) (h : A ⊆ orthant d) : ∃ (S : E d → ℝ) (N : ℝ), wea_reg S ∧
      (∀ x, 0 ≤ S x) ∧ 1 ≤ N ∧ (∀ x, 0 ≤ wea_adj c S x + N * S x) ∧ ∀ x ∈ A, 0 < S x := by
  refine hA.induction_on (p := fun A => ∃ (S : E d → ℝ) (N : ℝ), wea_reg S ∧
      (∀ x, 0 ≤ S x) ∧ 1 ≤ N ∧ (∀ x, 0 ≤ wea_adj c S x + N * S x) ∧ ∀ x ∈ A, 0 < S x) ?_ ?_ ?_ ?_
  · refine ⟨0, 1, ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, fun _ => le_rfl, le_rfl,
      fun x => ?_, by simp⟩
    rw [wea_adj_zero (by simp)]
    simp
  · rintro s t hst ⟨S, N, h1, h2, h3, h4, h5⟩
    exact ⟨S, N, h1, h2, h3, h4, fun x hx => h5 x (hst hx)⟩
  · rintro s t ⟨S, N, h1, h2, h3, h4, h5⟩ ⟨S', N', h1', h2', h3', h4', h5'⟩
    obtain ⟨h6, h7⟩ := wea_reg_lin hc h1 h1' 1
    refine ⟨_, N + N', h6, fun x => ?_, by linarith, fun x => ?_, fun x hx => ?_⟩
    · linarith [h2 x, h2' x]
    · rw [h7]
      nlinarith [h4 x, h4' x, h2 x, h2' x]
    · rcases hx with hx | hx
      · linarith [h5 x hx, h2' x]
      · linarith [h5' x hx, h2 x]
  · intro x hx
    obtain ⟨S, N, h1, h2, h3, h4, h5⟩ := wea_bump hc (h hx)
    exact ⟨{y | 0 < S y}, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const h1.1.continuous).mem_nhds h5), S, N, h1, h2, h3, h4,
      fun _ h => h⟩

variable {c : E d → E d} {p : ℝ → E d → Measure (E d)}
  {q : E d → E d → ℝ → E d → Measure (E d)}

/-- An eigenfunction of the semigroup solves the elliptic equation weakly. -/
private theorem weak_eq (K : KD d c p q) {g : orthant d →ᵇ ℂ} {ν : ℂ}
    (hg : ∀ t : ℝ, 0 ≤ t → ∀ x, ∫ y, g y ∂pX p t x = Complex.exp (ν * t) * g x)
    {ζ : E d → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hs : HasCompactSupport ζ)
    (ht : tsupport ζ ⊆ orthant d) :
    ∫ x, ext g x * ((∑ i, (pd i (pd i ζ) x / 2 - pd i (fun y => c y i * ζ y) x) : ℝ) : ℂ) =
      ν * ∫ x, ext g x * (ζ x : ℂ) := by
  have hc := K.c_smooth
  have hr : wea_reg ζ := ⟨hζ.of_le (by simp), hs, ht⟩
  obtain ⟨S, N, h1, h2, h3, h4, h5⟩ := wea_super hc hs ht
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn
    (f := fun x => (2 * |ζ x| + |wea_adj c ζ x|) / S x)
    (((hζ.continuous.abs.const_mul 2).add (wea_adj_cont hc hr).abs).continuousOn.div
      h1.1.continuous.continuousOn fun x hx => (h5 x hx).ne')
  have hM' : ∀ x ∈ tsupport ζ, 2 * |ζ x| + |wea_adj c ζ x| ≤ |M| * S x := fun x hx =>
    (div_le_iff₀ (h5 x hx)).1 ((le_abs_self _).trans ((hM x hx).trans (le_abs_self M)))
  obtain ⟨h6, h7⟩ := wea_reg_lin hc hr h1 |M|
  have hz : ∀ x ∉ tsupport ζ, ζ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have a1 := wea_good K hg h1 h2 h3 h4
  have a2 := wea_good K hg h6 (fun x => ?_) (N := 2 * (N + 1)) (by linarith) (fun x => ?_)
  · have hI : ∀ {u Z : E d → ℝ}, Continuous u → HasCompactSupport Z →
        (∀ x ∉ tsupport Z, u x = 0) → Integrable fun x => u x • ext g x := fun hu hZ h =>
      (hu.integrable_of_hasCompactSupport (HasCompactSupport.intro hZ h)).smul_bdd ‖g‖
        (wea_ext_meas g).aestronglyMeasurable (Eventually.of_forall (wea_ext_le g))
    have b1 := hI (wea_adj_cont hc hr) hs fun x hx => wea_adj_zero hx
    have b2 := hI hζ.continuous hs hz
    have b3 : Integrable fun x => |M| • wea_adj c S x • ext g x :=
      (hI (wea_adj_cont hc h1) h1.2.1 fun x hx => wea_adj_zero hx).smul |M|
    have b4 : Integrable fun x => |M| • S x • ext g x :=
      (hI h1.1.continuous h1.2.1 fun x hx => image_eq_zero_of_notMem_tsupport hx).smul |M|
    simp_rw [h7, add_smul, mul_smul] at a2
    rw [integral_add b1 b3, integral_add b2 b4, integral_smul, integral_smul, a1] at a2
    simp_rw [Complex.real_smul] at a2
    have e : ∀ u : E d → ℝ, ∫ x, ext g x * (u x : ℂ) = ∫ x, (u x : ℂ) * ext g x := fun u => by
      simp_rw [mul_comm]
    refine (e (wea_adj c ζ)).trans ?_
    rw [e]
    linear_combination a2
  · by_cases hx : x ∈ tsupport ζ
    · linarith [hM' x hx, neg_abs_le (ζ x), abs_nonneg (ζ x), abs_nonneg (wea_adj c ζ x)]
    · rw [hz x hx]
      have := h2 x
      positivity
  · have h8 : 0 ≤ |M| * (wea_adj c S x + N * S x) := mul_nonneg (abs_nonneg _) (h4 x)
    have h9 : 0 ≤ |M| * S x := mul_nonneg (abs_nonneg _) (h2 x)
    rw [h7]
    by_cases hx : x ∈ tsupport ζ
    · have h10 : 0 ≤ (N + 1) * (|M| * S x + 2 * ζ x) := mul_nonneg (by linarith)
        (by linarith [hM' x hx, neg_abs_le (ζ x), abs_nonneg (wea_adj c ζ x)])
      linarith [hM' x hx, neg_abs_le (wea_adj c ζ x), abs_nonneg (ζ x)]
    · rw [hz x hx, wea_adj_zero hx]
      nlinarith

end

section

section Low

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- A subeigenvector of a nonnegative matrix gives a large eigenvalue. -/
private theorem low_spec {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ} {κ : ℝ}
    (hκ : 0 < κ)
    (hN : ∀ i j, 0 ≤ N i j) {h : ι → ℝ} (h0 : ∀ i, 0 ≤ h i) (hne : h ≠ 0)
    (hs : ∀ i, κ * h i ≤ N.mulVec h i) :
    ∃ z ∈ spectrum ℂ (N.map (algebraMap ℝ ℂ)), κ ≤ ‖z‖ := by
  obtain ⟨i₁, h₁⟩ := Function.ne_iff.1 hne
  have : Nonempty ι := ⟨i₁⟩
  obtain ⟨z, hz, hr⟩ := spectrum.exists_nnNorm_eq_spectralRadius (N.map (algebraMap ℝ ℂ))
  refine ⟨z, hz, ?_⟩
  have hp : ∀ n i, κ ^ n * h i ≤ (N ^ n).mulVec h i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro i
      rw [pow_succ' N, ← Matrix.mulVec_mulVec, pow_succ, mul_assoc]
      calc κ ^ n * (κ * h i) ≤ κ ^ n * N.mulVec h i := by gcongr; exact hs i
        _ = ∑ j, N i j * (κ ^ n * h j) := by
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hN i j)
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max h
  have hpos : 0 < h i₀ := ((h0 i₁).lt_of_ne' h₁).trans_le (hi₀ i₁)
  have hb : ∀ n, κ ^ n ≤ ‖(N.map (algebraMap ℝ ℂ)) ^ n‖ := by
    intro n
    have e : ((N.map (algebraMap ℝ ℂ)) ^ n).mulVec (fun i => (h i : ℂ)) i₀ =
        (((N ^ n).mulVec h i₀ : ℝ) : ℂ) := by
      rw [← Matrix.map_pow]
      simp [Matrix.mulVec, dotProduct]
    have h2 := (norm_le_pi_norm _ i₀).trans (Matrix.linfty_opNorm_mulVec
      ((N.map (algebraMap ℝ ℂ)) ^ n) fun i => (h i : ℂ))
    have h3 : ‖fun i => (h i : ℂ)‖ ≤ h i₀ := (pi_norm_le_iff_of_nonneg hpos.le).2 fun i => by
      simpa [abs_of_nonneg (h0 i)] using hi₀ i
    rw [e, Complex.norm_real, Real.norm_eq_abs] at h2
    exact le_of_mul_le_mul_right (((hp n i₀).trans (le_abs_self _)).trans
      (h2.trans (by gcongr))) hpos
  have hl : ENNReal.ofReal κ ≤ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) := by
    refine ge_of_tendsto (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius _) ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    refine ENNReal.ofReal_le_ofReal ?_
    calc κ = (κ ^ n) ^ (1 / n : ℝ) := by rw [one_div, Real.pow_rpow_inv_natCast hκ.le hn]
      _ ≤ _ := by gcongr; exact hb n
  exact ENNReal.ofReal_le_coe.1 (hl.trans_eq hr.symm)

/-- Powers of complex numbers in a narrow sector. -/
private theorem low_re {z : ℂ} {ε : ℝ} {k : ℕ} (hk : 0 < k) (hε : 0 < ε) (hεk : k * ε ≤ 1)
    (h : |z.im| ≤ ε * z.re) : ‖z‖ ^ k / 2 ≤ (z ^ k).re := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [hk.ne']
  have hr : 0 < z.re := by
    refine lt_of_le_of_ne (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h) hε) fun h0 => hz ?_
    rw [← h0, mul_zero] at h
    exact Complex.ext h0.symm (abs_nonpos_iff.1 h)
  have ha := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hr)
  have h1 : |z.arg| ≤ ε := by
    have h2 : |z.arg| ≤ |Real.tan z.arg| := by
      refine (Real.le_tan (abs_nonneg _) ha).trans ?_
      rcases abs_choice z.arg with h | h <;> rw [h]
      exacts [le_abs_self _, by rw [Real.tan_neg]; exact neg_le_abs _]
    rw [Complex.tan_arg, abs_div, abs_of_pos hr] at h2
    exact h2.trans ((div_le_iff₀ hr).2 h)
  have e : (z ^ k).re = ‖z‖ ^ k * Real.cos (k * z.arg) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, mul_pow, ← Complex.exp_nat_mul,
      ← mul_assoc, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    norm_cast
    rw [Complex.exp_ofReal_mul_I_re]
  have h3 : (k * z.arg) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_mul, Nat.abs_cast]
    exact (by gcongr : (k : ℝ) * |z.arg| ≤ k * ε).trans hεk
  rw [e, div_eq_mul_inv]
  gcongr
  linarith [Real.one_sub_sq_div_two_le_cos (x := k * z.arg)]

/-- One block. -/
private theorem low_block {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ} {k : ℕ}
    (hk : 0 < k)
    (hN : ∀ i j, 0 ≤ N i j) {ε κ : ℝ} (hε : 0 < ε) (hεk : k * ε ≤ 1) (hκ : 0 < κ)
    (hang : ∀ g h : ι → ℝ, |(∑ i, N.mulVec h i * g i) - ∑ i, N.mulVec g i * h i| ≤
      ε * ((∑ i, N.mulVec g i * g i) + ∑ i, N.mulVec h i * h i))
    {h : ι → ℝ} (h0 : ∀ i, 0 ≤ h i) (hne : h ≠ 0) (hs : ∀ i, κ * h i ≤ N.mulVec h i) :
    κ ^ k / 2 ≤ (N ^ k).trace := by
  set A : Matrix ι ι ℂ := N.map (algebraMap ℝ ℂ) with hA
  have hsec : ∀ z ∈ spectrum ℂ A, ‖z‖ ^ k / 2 ≤ (z ^ k).re := by
    intro z hz
    refine low_re hk hε hεk ?_
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
    obtain ⟨u, hu⟩ := hz.exists_hasEigenvector
    have h1 : ∀ i, A.mulVec u i = z * u i := fun i => by
      simpa using congrFun hu.apply_eq_smul i
    have hg : ∀ i, N.mulVec (fun i => (u i).re) i = z.re * (u i).re - z.im * (u i).im := by
      intro i
      rw [← Complex.mul_re, ← h1]
      simp [A, Matrix.mulVec, dotProduct]
    have hh : ∀ i, N.mulVec (fun i => (u i).im) i = z.re * (u i).im + z.im * (u i).re := by
      intro i
      rw [← Complex.mul_im, ← h1]
      simp [A, Matrix.mulVec, dotProduct]
    have h2 := hang (fun i => (u i).re) fun i => (u i).im
    simp only [hg, hh] at h2
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib] at h2
    have h3 : 0 < ∑ i, ((u i).re ^ 2 + (u i).im ^ 2) := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hu.2
      refine Finset.sum_pos' (fun i _ => by positivity) ⟨i, Finset.mem_univ i, ?_⟩
      have := Complex.normSq_pos.2 hi
      rw [Complex.normSq_apply] at this
      linarith
    refine le_of_mul_le_mul_right ?_ h3
    calc _ = |z.im * ∑ i, ((u i).re ^ 2 + (u i).im ^ 2)| := by rw [abs_mul, abs_of_pos h3]
      _ = _ := by
        rw [Finset.mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
      _ ≤ _ := h2
      _ = _ := by
        rw [mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨z, hz, hzκ⟩ := low_spec hκ hN h0 hne hs
  have ht : (N ^ k).trace = ((A ^ k).charpoly.roots.map Complex.re).sum := by
    have h1 : (N ^ k).trace = Complex.reAddGroupHom (A ^ k).trace := by
      rw [hA, ← Matrix.map_pow]
      simp [Matrix.trace]
    rw [h1, Matrix.trace_eq_sum_roots_charpoly (A ^ k), map_multiset_sum]
    rfl
  have hnn : ∀ x ∈ (A ^ k).charpoly.roots.map Complex.re, 0 ≤ x := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hx
    have hw' := Matrix.mem_spectrum_of_isRoot_charpoly (Polynomial.isRoot_of_mem_roots hw)
    rw [spectrum.map_pow_of_pos (𝕜 := ℂ) A hk] at hw'
    obtain ⟨y, hy, rfl⟩ := hw'
    exact (by positivity : (0 : ℝ) ≤ ‖y‖ ^ k / 2).trans (hsec y hy)
  have hm : (z ^ k).re ∈ (A ^ k).charpoly.roots.map Complex.re := by
    refine Multiset.mem_map_of_mem _ ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).2 ?_)
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.1 (spectrum.pow_mem_pow A k hz)
  rw [ht]
  calc κ ^ k / 2 ≤ ‖z‖ ^ k / 2 := by gcongr
    _ ≤ _ := hsec z hz
    _ ≤ _ := Multiset.single_le_sum hnn _ hm

end Low

/-- Trace of a power of a nonnegative matrix from diagonal blocks with small numerical angle. -/
private theorem trace_lower {ι : Type*} [Fintype ι] [DecidableEq ι] {M M₀ : Matrix ι ι ℝ} {J k : ℕ}
    (hk : 0 < k) (h0 : ∀ i j, 0 ≤ M₀ i j) (hle : ∀ i j, M₀ i j ≤ M i j) (s : Fin J → Finset ι)
    (hdis : Pairwise fun a b => Disjoint (s a) (s b)) {ε κ : ℝ} (hε : 0 < ε)
    (hεk : k * ε ≤ 1) (hκ : 0 < κ)
    (hang : ∀ a, ∀ g h : ι → ℝ, (∀ i ∉ s a, g i = 0) → (∀ i ∉ s a, h i = 0) →
      |(∑ i, M₀.mulVec h i * g i) - ∑ i, M₀.mulVec g i * h i| ≤
        ε * ((∑ i, M₀.mulVec g i * g i) + ∑ i, M₀.mulVec h i * h i))
    (hsub : ∀ a, ∃ h : ι → ℝ, (∀ i, 0 ≤ h i) ∧ (∀ i ∉ s a, h i = 0) ∧ h ≠ 0 ∧
      ∀ i ∈ s a, κ * h i ≤ M₀.mulVec h i) :
    J * κ ^ k / 2 ≤ (M ^ k).trace := by
  let N : Fin J → Matrix ι ι ℝ := fun a i j => if i ∈ s a ∧ j ∈ s a then M₀ i j else 0
  have hN0 : ∀ a i j, 0 ≤ N a i j := fun a i j => by
    simp only [N]
    split_ifs
    exacts [h0 i j, le_rfl]
  have hN1 : ∀ a i j, N a i j ≤ M i j := fun a i j => by
    simp only [N]
    split_ifs
    exacts [hle i j, (h0 i j).trans (hle i j)]
  have hP0 : ∀ a n i j, 0 ≤ (N a ^ n) i j := by
    intro a n
    induction n with
    | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ n ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hN0 a l j)
  have hsum : ∀ n i j, ∑ a, (N a ^ (n + 1)) i j ≤ (M ^ (n + 1)) i j := by
    intro n
    induction n with
    | zero =>
      intro i j
      simp only [zero_add, pow_one]
      by_cases h : ∃ a, i ∈ s a
      · obtain ⟨a, ha⟩ := h
        rw [Finset.sum_eq_single a]
        · exact hN1 a i j
        · intro b _ hb
          exact ite_eq_right_iff.2 fun h => (Finset.disjoint_left.1 (hdis hb) h.1 ha).elim
        · simp
      · push Not at h
        simpa [N, h] using (h0 i j).trans (hle i j)
    | succ n ih =>
      intro i j
      simp only [pow_succ _ (n + 1), Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun l _ => ?_
      calc _ ≤ ∑ a, (N a ^ (n + 1)) i l * M l j :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hN1 a l j) (hP0 a _ i l)
        _ = (∑ a, (N a ^ (n + 1)) i l) * M l j := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (ih i l) ((h0 l j).trans (hle l j))
  have hb : ∀ a, κ ^ k / 2 ≤ (N a ^ k).trace := by
    intro a
    obtain ⟨h, h1, h2, h3, h4⟩ := hsub a
    have key : ∀ g h : ι → ℝ, ∑ i, (N a).mulVec h i * g i =
        ∑ i, M₀.mulVec (fun i => if i ∈ s a then h i else 0) i * if i ∈ s a then g i else 0 := by
      intro g h
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s a
      · simp [N, hi, Matrix.mulVec, dotProduct]
      · simp [N, hi, Matrix.mulVec, dotProduct]
    refine low_block hk (hN0 a) hε hεk hκ (fun g h => ?_) h1 h3 fun i => ?_
    · simp only [key]
      exact hang a _ _ (fun i hi => by simp [hi]) fun i hi => by simp [hi]
    · by_cases hi : i ∈ s a
      · refine (h4 i hi).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
        by_cases hj : j ∈ s a
        · simp [N, hi, hj]
        · simp [h2 j hj]
      · simp [N, hi, h2 i hi, Matrix.mulVec, dotProduct]
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by lia⟩
  calc J * κ ^ (n + 1) / 2 = ∑ _a : Fin J, κ ^ (n + 1) / 2 := by simp; ring
    _ ≤ ∑ a, (N a ^ (n + 1)).trace := Finset.sum_le_sum fun a _ => hb a
    _ = ∑ i, ∑ a, (N a ^ (n + 1)) i i := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ => hsum n i i

end

section

/-! Averages over coarse cubes as matrices of small rank. -/

/-- Incidence matrix of fine cubes and coarse cubes. -/
private def hsb_A (d m j : ℕ) : Matrix (Fin d → Fin (4 ^ m)) (Fin d → Fin (8 ^ j)) ℝ := fun I K =>
  if ∀ i, (I i : ℕ) / 2 ^ (m - j) = K i then 1 else 0

/-- Averages over coarse cubes of side `2 ^ (-j)` inside `[0, 4 ^ j) ^ d`, zero elsewhere. -/
private def hsb_F (d m j : ℕ) : Matrix (Fin d → Fin (4 ^ m)) (Fin d → Fin (4 ^ m)) ℝ :=
  hsb_A d m j * ((((2 : ℝ) ^ (m - j)) ^ d)⁻¹ • (hsb_A d m j).transpose)

private theorem hsb_rank (d m j : ℕ) : (hsb_F d m j).rank ≤ 2 ^ (3 * d * j) := by
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 8 = 2 ^ 3 by norm_num,
    ← pow_mul, ← pow_mul]
  exact le_of_eq (by ring)

private theorem hsb_card1 {N L : ℕ} (hL : 0 < L) (hLN : L ∣ N) (a : Fin N) :
    (Finset.univ.filter fun b : Fin N => (b : ℕ) / L = (a : ℕ) / L).card = L := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  have : (Finset.univ.filter fun b : Fin N => (b : ℕ) / L = (a : ℕ) / L).image Fin.val =
      Finset.Ico ((a : ℕ) / L * L) ((a : ℕ) / L * L + L) := by
    ext b
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    have key : b / L = (a : ℕ) / L ↔ (a : ℕ) / L * L ≤ b ∧ b < (a : ℕ) / L * L + L := by
      rw [Nat.div_eq_iff hL]
      omega
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact key.1 hb
    · intro hb
      refine ⟨⟨b, ?_⟩, key.2 hb, rfl⟩
      obtain ⟨r, rfl⟩ := hLN
      have h1 : (a : ℕ) / L < r := Nat.div_lt_of_lt_mul a.2
      calc b < ((a : ℕ) / L + 1) * L := by linarith [hb.2]
        _ ≤ r * L := Nat.mul_le_mul_right _ h1
        _ = L * r := mul_comm _ _
  rw [this, Nat.card_Ico]
  omega

private theorem hsb_card {d m j : ℕ} (hj : j ≤ m) (I : Fin d → Fin (4 ^ m)) :
    (Finset.univ.filter fun J : Fin d → Fin (4 ^ m) =>
      ∀ i, (J i : ℕ) / 2 ^ (m - j) = (I i : ℕ) / 2 ^ (m - j)).card = (2 ^ (m - j)) ^ d := by
  have : (Finset.univ.filter fun J : Fin d → Fin (4 ^ m) =>
      ∀ i, (J i : ℕ) / 2 ^ (m - j) = (I i : ℕ) / 2 ^ (m - j)) =
      Fintype.piFinset fun i => Finset.univ.filter fun b : Fin (4 ^ m) =>
        (b : ℕ) / 2 ^ (m - j) = (I i : ℕ) / 2 ^ (m - j) := by
    ext J
    simp
  have hd : 2 ^ (m - j) ∣ 4 ^ m := by
    rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul]
    exact pow_dvd_pow _ (by omega)
  rw [this, Fintype.card_piFinset]
  simp [hsb_card1 (Nat.two_pow_pos _) hd]

private theorem hsb_F_apply (d m j : ℕ) (I J : Fin d → Fin (4 ^ m)) :
    hsb_F d m j I J = if (∀ i, (I i : ℕ) / 2 ^ (m - j) < 8 ^ j) ∧
      ∀ i, (J i : ℕ) / 2 ^ (m - j) = (I i : ℕ) / 2 ^ (m - j)
      then (((2 : ℝ) ^ (m - j)) ^ d)⁻¹ else 0 := by
  simp only [hsb_F, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, hsb_A,
    smul_eq_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single (fun i => (⟨(I i : ℕ) / 2 ^ (m - j), h.1 i⟩ : Fin (8 ^ j)))]
    · simp [h.2]
    · intro K _ hK
      rw [ite_eq_right, zero_mul]
      intro h'
      exact hK (funext fun i => Fin.ext (h' i).symm)
    · simp
  · refine Finset.sum_eq_zero fun K _ => ?_
    by_cases h1 : ∀ i, (I i : ℕ) / 2 ^ (m - j) = K i
    · rw [ite_eq_right (c := ∀ i, (J i : ℕ) / 2 ^ (m - j) = K i), mul_zero, mul_zero]
      intro h2
      exact h ⟨fun i => (h1 i).trans_lt (K i).2, fun i => (h2 i).trans (h1 i).symm⟩
    · rw [ite_eq_right h1, zero_mul]

private theorem hsb_F_top (d m : ℕ) : hsb_F d m m = 1 := by
  ext I J
  rw [hsb_F_apply, Matrix.one_apply]
  have h1 : ∀ i, (I i : ℕ) / 2 ^ (m - m) < 8 ^ m := fun i => by
    simpa using (I i).2.trans_le (Nat.pow_le_pow_left (by norm_num) m)
  have h2 : (∀ i, (J i : ℕ) / 2 ^ (m - m) = (I i : ℕ) / 2 ^ (m - m)) ↔ I = J := by
    simp only [Nat.sub_self, pow_zero, Nat.div_one, funext_iff, Fin.ext_iff]
    exact forall_congr' fun i => eq_comm
  by_cases h : I = J
  · rw [ite_eq_left ⟨h1, h2.2 h⟩, ite_eq_left h]
    simp
  · rw [ite_eq_right fun h' => h (h2.1 h'.2), ite_eq_right h]

/-- The class of `I`, and the averaging operator on it. -/
private theorem hsb_F_mulVec (d m j : ℕ) (u : (Fin d → Fin (4 ^ m)) → ℝ) (I : Fin d → Fin (4 ^ m)) :
    (hsb_F d m j).mulVec u I = if ∀ i, (I i : ℕ) / 2 ^ (m - j) < 8 ^ j then
      (((2 : ℝ) ^ (m - j)) ^ d)⁻¹ * ∑ J with ∀ i, (J i : ℕ) / 2 ^ (m - j) =
        (I i : ℕ) / 2 ^ (m - j), u J else 0 := by
  simp only [Matrix.mulVec, dotProduct, hsb_F_apply]
  split_ifs with h
  · rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun J _ => ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.2 h2
    · exact absurd ⟨h, h2⟩ h1
    · simp
  · simp [h]

private theorem hsb_sub {d m j : ℕ} (hj : j ≤ m) (u : (Fin d → Fin (4 ^ m)) → ℝ) :
    ∑ I, ((u - (hsb_F d m j).mulVec u) I) ^ 2 ≤
      (∑ I with ¬ ∀ i, (I i : ℕ) / 2 ^ (m - j) < 8 ^ j, u I ^ 2) +
      (((2 : ℝ) ^ (m - j)) ^ d)⁻¹ * ∑ I, ∑ J with ∀ i, (J i : ℕ) / 2 ^ (m - j) =
        (I i : ℕ) / 2 ^ (m - j), (u J - u I) ^ 2 := by
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun I _ => ?_
  have hL : (0 : ℝ) < ((2 : ℝ) ^ (m - j)) ^ d := by positivity
  have h0 : 0 ≤ (((2 : ℝ) ^ (m - j)) ^ d)⁻¹ * ∑ J with ∀ i, (J i : ℕ) / 2 ^ (m - j) =
      (I i : ℕ) / 2 ^ (m - j), (u J - u I) ^ 2 := by positivity
  rw [Pi.sub_apply, hsb_F_mulVec]
  by_cases h : ∀ i, (I i : ℕ) / 2 ^ (m - j) < 8 ^ j
  · rw [ite_eq_left h, ite_eq_right (not_not.2 h), zero_add]
    have hc := sq_sum_le_card_mul_sum_sq (s := Finset.univ.filter fun J : Fin d → Fin (4 ^ m) =>
      ∀ i, (J i : ℕ) / 2 ^ (m - j) = (I i : ℕ) / 2 ^ (m - j)) (f := fun J => u J - u I)
    rw [Finset.sum_sub_distrib, Finset.sum_const, hsb_card hj, nsmul_eq_mul] at hc
    push_cast at hc
    set S := ∑ J with ∀ i, (J i : ℕ) / 2 ^ (m - j) = (I i : ℕ) / 2 ^ (m - j), u J
    set L := ((2 : ℝ) ^ (m - j)) ^ d
    have : (u I - L⁻¹ * S) ^ 2 = (L⁻¹) ^ 2 * (S - L * u I) ^ 2 := by
      field_simp
      ring
    rw [this]
    refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans (le_of_eq ?_)
    field_simp
  · rw [ite_eq_right h, ite_eq_left h, sub_zero]
    linarith

private theorem hsb_contr {d m j : ℕ} (hj : j ≤ m) (g : (Fin d → Fin (4 ^ m)) → ℝ) :
    ∑ I, ((g - (hsb_F d m j).mulVec g) I) ^ 2 ≤ ∑ I, g I ^ 2 := by
  have hL : (0 : ℝ) < ((2 : ℝ) ^ (m - j)) ^ d := by positivity
  have hsym : (hsb_F d m j).transpose = hsb_F d m j := by
    simp [hsb_F, Matrix.transpose_mul]
  have hid : hsb_F d m j * hsb_F d m j = hsb_F d m j := by
    ext I J
    have := hsb_F_mulVec d m j (fun K => hsb_F d m j K J) I
    rw [Matrix.mul_apply]
    simp only [Matrix.mulVec, dotProduct] at this
    rw [this]
    split_ifs with h
    · rw [Finset.sum_congr rfl (g := fun _ => hsb_F d m j I J), Finset.sum_const, hsb_card hj,
        nsmul_eq_mul]
      · push_cast
        field_simp
      · intro K hK
        have hK := (Finset.mem_filter.1 hK).2
        simp only [hsb_F_apply, hK]
    · rw [hsb_F_apply, ite_eq_right fun h' => h h'.1]
  have h1 : (hsb_F d m j).mulVec g ⬝ᵥ (hsb_F d m j).mulVec g =
      g ⬝ᵥ (hsb_F d m j).mulVec g := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hsym, hid, dotProduct_comm,
      ← Matrix.mulVec_transpose, hsym]
  have h2 : ∑ I, ((g - (hsb_F d m j).mulVec g) I) ^ 2 = ∑ I, g I ^ 2 -
      (hsb_F d m j).mulVec g ⬝ᵥ (hsb_F d m j).mulVec g := by
    have : (hsb_F d m j).mulVec g ⬝ᵥ (hsb_F d m j).mulVec g =
      2 * (g ⬝ᵥ (hsb_F d m j).mulVec g) -
        (hsb_F d m j).mulVec g ⬝ᵥ (hsb_F d m j).mulVec g := by linarith
    rw [this]
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.sub_apply]
    exact Finset.sum_congr rfl fun I _ => by ring
  rw [h2]
  have : 0 ≤ (hsb_F d m j).mulVec g ⬝ᵥ (hsb_F d m j).mulVec g :=
    Finset.sum_nonneg fun I _ => mul_self_nonneg _
  linarith

end

section

/-! Translation estimate for functions vanishing on the faces of a box. -/

variable {d : ℕ}

private theorem hsb_cs {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ μ.real univ * ∫ x, f x ^ 2 ∂μ := by
  set a := μ.real univ
  set b := ∫ x, f x ∂μ
  have h0 : 0 ≤ ∫ x, (a * f x - b) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have h1 : ∫ x, (a * f x - b) ^ 2 ∂μ = a * (a * (∫ x, f x ^ 2 ∂μ) - b ^ 2) := by
    have : ∀ x, (a * f x - b) ^ 2 = a ^ 2 * f x ^ 2 - 2 * a * b * f x + b ^ 2 := fun x => by ring
    simp_rw [this]
    rw [integral_add (f := fun x => a ^ 2 * f x ^ 2 - 2 * a * b * f x) (g := fun _ => b ^ 2)
      ((hf2.const_mul _).sub (hf.const_mul _)) (integrable_const _),
      integral_sub (hf2.const_mul _) (hf.const_mul _), integral_const_mul, integral_const_mul,
      integral_const, smul_eq_mul]
    change a ^ 2 * _ - 2 * a * b * b + a * b ^ 2 = _
    ring
  rcases (measureReal_nonneg : 0 ≤ μ.real univ).eq_or_lt with ha | ha
  · have : μ = 0 := by
      rwa [eq_comm, measureReal_eq_zero_iff, Measure.measure_univ_eq_zero] at ha
    simp [b, this]
  · rw [h1] at h0
    linarith [nonneg_of_mul_nonneg_right h0 ha]

private theorem hsb_open_orthant : IsOpen (orthant d) := by
  have : orthant d = Set.pi univ fun _ => Ioi 0 := by
    ext x
    simp [orthant]
  rw [this]
  exact isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi

private theorem hsb_open_box (α β : E d) : IsOpen (box α β) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

private theorem hsb_closure_box {α β : E d} : closure (box α β) ⊆ Icc α β :=
  closure_minimal (fun _ hx => ⟨fun i => (hx i trivial).1.le, fun i => (hx i trivial).2.le⟩)
    isClosed_Icc

private theorem hsb_closure_orthant {α β : E d} (hα : ∀ i, 0 < α i) :
    closure (box α β) ⊆ orthant d := fun _ hx i =>
  (hα i).trans_le ((hsb_closure_box hx).1 i)

/-- One dimensional estimate along a segment that starts in the box. -/
private theorem hsb_line {α β : E d} (hα : ∀ i, 0 < α i) {V : E d → ℝ}
    (hV : ContDiffOn ℝ 1 V (orthant d)) (h0 : ∀ y ∈ frontier (box α β), V y = 0)
    {x : E d} (hx : x ∈ box α β) (z : E d) :
    ENNReal.ofReal (((box α β).indicator V (x + z) - (box α β).indicator V x) ^ 2) ≤
      ∫⁻ t in Icc (0 : ℝ) 1, (box α β).indicator
        (fun y => ENNReal.ofReal ((fderiv ℝ V y z) ^ 2)) (x + t • z) := by
  have hO := hsb_open_box α β
  obtain ⟨s, hs0, hs1, hsD, hsV⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      (∀ r, 0 ≤ r → r < s → x + r • z ∈ box α β) ∧
      (box α β).indicator V (x + z) = V (x + s • z) ∧ x + s • z ∈ closure (box α β) := by
    set T : Set ℝ := Icc 0 1 ∩ (fun t : ℝ => x + t • z) ⁻¹' (box α β)ᶜ with hT
    have hTc : IsClosed T := isClosed_Icc.inter (hO.isClosed_compl.preimage (by fun_prop))
    by_cases hz : x + z ∈ box α β
    · refine ⟨1, zero_le_one, le_rfl, fun r hr hr1 => ?_, ?_, subset_closure (by simpa using hz)⟩
      · have hc : Convex ℝ (box α β) := convex_pi fun i _ => convex_Ioo _ _
        have := hc hx hz (sub_nonneg.2 hr1.le) hr (by ring)
        convert this using 1
        module
      · rw [indicator_of_mem hz, one_smul]
    · have hne : T.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using hz⟩
      have hb : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
      have hm := hTc.csInf_mem hne hb
      have hlt : ∀ r, 0 ≤ r → r < sInf T → x + r • z ∈ box α β := fun r hr hr1 => by
        by_contra hr2
        exact absurd (csInf_le hb ⟨⟨hr, hr1.le.trans hm.1.2⟩, hr2⟩) (not_le.2 hr1)
      have hpos : 0 < sInf T := by
        rcases hm.1.1.eq_or_lt with h | h
        · exact absurd hx (by simpa [← h] using hm.2)
        · exact h
      have hcl : x + sInf T • z ∈ closure (box α β) := by
        have h1 : sInf T ∈ closure (Ico 0 (sInf T)) := by
          rw [closure_Ico hpos.ne]
          exact ⟨hpos.le, le_rfl⟩
        have h2 : Continuous fun t : ℝ => x + t • z := by fun_prop
        have h3 : (fun t : ℝ => x + t • z) '' Ico 0 (sInf T) ⊆ box α β := by
          rintro _ ⟨r, hr, rfl⟩
          exact hlt r hr.1 hr.2
        exact closure_mono h3 (image_closure_subset_closure_image h2 ⟨_, h1, rfl⟩)
      refine ⟨sInf T, hm.1.1, hm.1.2, hlt, ?_, hcl⟩
      rw [indicator_of_notMem hz, h0]
      exact ⟨hcl, by rw [hO.interior_eq]; exact hm.2⟩
  have hcl : ∀ r ∈ Icc 0 s, x + r • z ∈ orthant d := fun r hr => by
    refine hsb_closure_orthant (β := β) hα ?_
    rcases hr.2.eq_or_lt with h | h
    · exact h ▸ hsV.2
    · exact subset_closure (hsD r hr.1 h)
  have hc : ContinuousOn (fun r : ℝ => fderiv ℝ V (x + r • z) z) (Icc 0 s) :=
    ((hV.continuousOn_fderiv_of_isOpen hsb_open_orthant le_rfl).comp
      (by fun_prop : Continuous fun r : ℝ => x + r • z).continuousOn hcl).clm_apply
      continuousOn_const
  have hF : ∫ r in (0 : ℝ)..s, fderiv ℝ V (x + r • z) z = V (x + s • z) - V x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r : ℝ => V (x + r • z))]
    · simp
    · intro r hr
      rw [uIcc_of_le hs0] at hr
      have h1 := ((hV.contDiffAt (hsb_open_orthant.mem_nhds (hcl r hr))).differentiableAt
        one_ne_zero).hasFDerivAt
      have h2 : HasDerivAt (fun r : ℝ => x + r • z) z r := by
        simpa using ((hasDerivAt_id r).smul_const z).const_add x
      exact h1.comp_hasDerivAt r h2
    · exact (hc.mono (by rw [uIcc_of_le hs0])).intervalIntegrable
  rw [hsV.1, indicator_of_mem hx, ← hF, intervalIntegral.integral_of_le hs0]
  have hi : IntegrableOn (fun r : ℝ => (fderiv ℝ V (x + r • z) z) ^ 2) (Ioc 0 s) :=
    ((hc.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hcs := hsb_cs (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hi
  have hnn : 0 ≤ ∫ r in Ioc 0 s, (fderiv ℝ V (x + r • z) z) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hvol : (volume.restrict (Ioc 0 s)).real univ = s := by
    simp [measureReal_restrict_apply, hs0]
  rw [hvol] at hcs
  refine (ENNReal.ofReal_le_ofReal (hcs.trans (mul_le_of_le_one_left hnn hs1))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),
    ← restrict_Ico_eq_restrict_Ioc, setLIntegral_congr_fun measurableSet_Ico
      (g := fun t => (box α β).indicator
        (fun y => ENNReal.ofReal ((fderiv ℝ V y z) ^ 2)) (x + t • z))]
  · exact lintegral_mono_set fun r hr => ⟨hr.1, hr.2.le.trans hs1⟩
  · intro r hr
    simp only
    rw [indicator_of_mem (hsD r hr.1 hr.2)]

/-- Translation estimate in the mean. -/
private theorem hsb_trans {α β : E d} (hα : ∀ i, 0 < α i) {V : E d → ℝ}
    (hV : ContDiffOn ℝ 1 V (orthant d)) (h0 : ∀ y ∈ frontier (box α β), V y = 0) (z : E d) :
    ∫⁻ x, ENNReal.ofReal (((box α β).indicator V (x + z) - (box α β).indicator V x) ^ 2) ≤
      2 * ∫⁻ x in box α β, ENNReal.ofReal ((fderiv ℝ V x z) ^ 2) := by
  have hO := hsb_open_box α β
  set H : E d → ℝ≥0∞ := (box α β).indicator fun y => ENNReal.ofReal ((fderiv ℝ V y z) ^ 2)
  have hH : Measurable H := Measurable.indicator
    ((measurable_fderiv_apply_const ℝ V z).pow_const 2).ennreal_ofReal hO.measurableSet
  have h1 : ∀ x, ENNReal.ofReal
      (((box α β).indicator V (x + z) - (box α β).indicator V x) ^ 2) ≤
      (∫⁻ t in Icc (0 : ℝ) 1, H (x + t • z)) + ∫⁻ t in Icc (0 : ℝ) 1, H (x + (1 - t) • z) := by
    intro x
    by_cases hx : x ∈ box α β
    · exact (hsb_line hα hV h0 hx z).trans le_self_add
    by_cases hx' : x + z ∈ box α β
    · have := hsb_line hα hV h0 hx' (-z)
      rw [add_neg_cancel_right, sub_sq_comm] at this
      refine this.trans (le_trans (le_of_eq ?_) le_add_self)
      refine lintegral_congr fun t => ?_
      rw [show x + z + t • -z = x + (1 - t) • z by module]
      simp only [H, map_neg, neg_sq]
    · simp [hx, hx']
  have h2 : ∀ g : ℝ → ℝ, Measurable g →
      ∫⁻ x, ∫⁻ t in Icc (0 : ℝ) 1, H (x + g t • z) = ∫⁻ x, H x := fun g hg => by
    rw [lintegral_lintegral_swap]
    · simp [lintegral_add_right_eq_self H]
    · exact (hH.comp (measurable_fst.add ((hg.comp measurable_snd).smul_const z))).aemeasurable
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  rw [lintegral_add_left, h2 (fun t => t) measurable_id, h2 (fun t => 1 - t) (by fun_prop),
    ← two_mul, lintegral_indicator hO.measurableSet]
  exact Measurable.lintegral_prod_right'
    (f := fun p : E d × ℝ => H (p.1 + p.2 • z)) (hH.comp (by fun_prop))

end

section

/-! Averages over dyadic cubes and their distance to averages over coarser cubes. -/

variable {d : ℕ}

/-- Dyadic cubes with integer labels. -/
private def hsb_q (m : ℕ) (K : Fin d → ℤ) : Set (E d) :=
  Set.pi univ fun i => Ico ((K i : ℝ) / 2 ^ m) (((K i : ℝ) + 1) / 2 ^ m)

/-- Averages over dyadic cubes. -/
private def hsb_U (m : ℕ) (w : E d → ℝ) (K : Fin d → ℤ) : ℝ :=
  ((2 : ℝ) ^ m) ^ d * ∫ x in hsb_q m K, w x

/-- Integer label of a cube. -/
private def hsb_c {m : ℕ} (I : Fin d → Fin (4 ^ m)) : Fin d → ℤ := fun i => ((I i : ℕ) : ℤ)

private theorem hsb_c_inj {m : ℕ} : Function.Injective (hsb_c (d := d) (m := m)) := fun I J h =>
  funext fun i => Fin.ext (by simpa [hsb_c] using congrFun h i)

private theorem hsb_cube {m : ℕ} (I : Fin d → Fin (4 ^ m)) : cube m I = hsb_q m (hsb_c I) := by
  ext x
  simp [cube, hsb_q, hsb_c]

private theorem hsb_q_meas (m : ℕ) (K : Fin d → ℤ) : MeasurableSet (hsb_q m K) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private theorem hsb_q_vol (m : ℕ) (K : Fin d → ℤ) :
    volume (hsb_q m K) = ENNReal.ofReal ((((2 : ℝ) ^ m) ^ d)⁻¹) := by
  rw [hsb_q, Real.volume_pi_Ico]
  have : ∀ i, ((K i : ℝ) + 1) / 2 ^ m - (K i : ℝ) / 2 ^ m = ((2 : ℝ) ^ m)⁻¹ := fun i => by ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity), inv_pow]

private theorem hsb_q_disj {m : ℕ} {K K' : Fin d → ℤ} (h : K ≠ K') :
    Disjoint (hsb_q m K) (hsb_q m K') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  refine h (funext fun i => ?_)
  have h1 := hx i trivial
  have h2 := hx' i trivial
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  rw [mem_Ico, div_le_iff₀ hp, lt_div_iff₀ hp] at h1 h2
  have h3 : (K i : ℝ) < K' i + 1 := h1.1.trans_lt h2.2
  have h4 : (K' i : ℝ) < K i + 1 := h2.1.trans_lt h1.2
  norm_cast at h3 h4
  omega

private theorem hsb_U_sq {m : ℕ} {w : E d → ℝ} (hw : Integrable w)
    (hw2 : Integrable fun x => w x ^ 2)
    (K : Fin d → ℤ) : hsb_U m w K ^ 2 ≤ ((2 : ℝ) ^ m) ^ d * ∫ x in hsb_q m K, w x ^ 2 := by
  have hf : IsFiniteMeasure (volume.restrict (hsb_q m K)) :=
    ⟨by rw [Measure.restrict_apply_univ, hsb_q_vol]; exact ENNReal.ofReal_lt_top⟩
  have h := hsb_cs hw.integrableOn hw2.integrableOn (μ := volume.restrict (hsb_q m K))
  rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter, Measure.real, hsb_q_vol,
    ENNReal.toReal_ofReal (by positivity)] at h
  rw [hsb_U, mul_pow]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  field_simp

private theorem hsb_sum_le {ι : Type*} {S : Finset ι} {m : ℕ} {κ : ι → Fin d → ℤ}
    (hκ : Function.Injective κ) {f : E d → ℝ} (hf : Integrable f) (h0 : ∀ x, 0 ≤ f x) :
    ∑ I ∈ S, ∫ x in hsb_q m (κ I), f x ≤ ∫ x, f x := by
  rw [← integral_biUnion_finset S (fun I _ => hsb_q_meas _ _)
    (fun I _ J _ h => hsb_q_disj (hκ.ne h)) fun I _ => hf.integrableOn]
  exact setIntegral_le_integral hf (Eventually.of_forall h0)

private theorem hsb_U_shift (m : ℕ) {w : E d → ℝ} (hw : Integrable w) (K z : Fin d → ℤ) :
    hsb_U m w (K + z) - hsb_U m w K =
      hsb_U m (fun x => w (x + fun i => (z i : ℝ) / 2 ^ m) - w x) K := by
  set v : E d := fun i => (z i : ℝ) / 2 ^ m
  have h1 : (fun x => x + v) ⁻¹' hsb_q m (K + z) = hsb_q m K := by
    ext x
    simp only [hsb_q, mem_preimage, Set.mem_pi, mem_univ, true_imp_iff, mem_Ico, Pi.add_apply,
      Int.cast_add, v]
    refine forall_congr' fun i => ?_
    rw [add_div, add_le_add_iff_right, add_right_comm, add_div _ (z i : ℝ), add_lt_add_iff_right]
  have h2 := (measurePreserving_add_right volume v).setIntegral_preimage_emb
    (measurableEmbedding_addRight v) w (hsb_q m (K + z))
  rw [h1] at h2
  rw [hsb_U, hsb_U, hsb_U, ← mul_sub, integral_sub _ hw.integrableOn, h2]
  exact (hw.comp_add_right v).integrableOn

section box

variable {α β : E d} {V : E d → ℝ}

private theorem hsb_w_cont (hα : ∀ i, 0 < α i) (hV : ContDiffOn ℝ 1 V (orthant d))
    (h0 : ∀ y ∈ frontier (box α β), V y = 0) : Continuous ((box α β).indicator V) :=
  continuous_indicator h0 (hV.continuousOn.mono (hsb_closure_orthant hα))

private theorem hsb_w_supp : HasCompactSupport ((box α β).indicator V) :=
  HasCompactSupport.intro (isCompact_Icc (a := α) (b := β)) fun _ hx =>
    indicator_of_notMem (fun h => hx (hsb_closure_box (subset_closure h))) _

private theorem hsb_on_box (hα : ∀ i, 0 < α i) {f : E d → ℝ} (hf : ContinuousOn f (orthant d)) :
    IntegrableOn f (box α β) :=
  ((hf.mono (hsb_closure_orthant hα)).integrableOn_compact
    (isCompact_Icc.of_isClosed_subset isClosed_closure hsb_closure_box)).mono_set subset_closure

private theorem hsb_fderiv (V : E d → ℝ) (x z : E d) : fderiv ℝ V x z = ∑ i, z i * pd i V x := by
  have : z = ∑ i, z i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [this]
  simp [pd]

private theorem hsb_pd_cont (hV : ContDiffOn ℝ 1 V (orthant d)) (i : Fin d) :
    ContinuousOn (pd i V) (orthant d) :=
  (hV.continuousOn_fderiv_of_isOpen hsb_open_orthant le_rfl).clm_apply continuousOn_const

private theorem hsb_shift_sum (hα : ∀ i, 0 < α i) (hV : ContDiffOn ℝ 1 V (orthant d))
    (h0 : ∀ y ∈ frontier (box α β), V y = 0) {ι : Type*} {S : Finset ι} {m j : ℕ} (hj : j ≤ m)
    {κ : ι → Fin d → ℤ} (hκ : Function.Injective κ) {z : Fin d → ℤ}
    (hz : ∀ i, |z i| ≤ 2 ^ (m - j)) :
    ∑ I ∈ S, (hsb_U m ((box α β).indicator V) (κ I + z) -
        hsb_U m ((box α β).indicator V) (κ I)) ^ 2 ≤
      ((2 : ℝ) ^ m) ^ d * ((1 / 2) ^ j) ^ 2 * (2 * d * ∫ x in box α β, ∑ i, pd i V x ^ 2) := by
  set w := (box α β).indicator V
  have hc : Continuous w := hsb_w_cont hα hV h0
  have hs : HasCompactSupport w := hsb_w_supp
  have hw : Integrable w := hc.integrable_of_hasCompactSupport hs
  set v : E d := fun i => (z i : ℝ) / 2 ^ m
  have hs' : HasCompactSupport fun x => w (x + v) - w x :=
    (hs.comp_homeomorph (Homeomorph.addRight v)).sub hs
  have hc' : Continuous fun x => w (x + v) - w x := by fun_prop
  have hs2 : HasCompactSupport fun x => (w (x + v) - w x) ^ 2 :=
    hs'.comp_left (g := fun s : ℝ => s ^ 2) (by simp)
  have hi : Integrable fun x => (w (x + v) - w x) ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hs2
  have hO := (hsb_open_box α β).measurableSet
  have hf : ContinuousOn (fun x => fderiv ℝ V x v ^ 2) (orthant d) :=
    ((hV.continuousOn_fderiv_of_isOpen hsb_open_orthant le_rfl).clm_apply
      continuousOn_const).pow 2
  have h1 : ∫ x, (w (x + v) - w x) ^ 2 ≤ 2 * ∫ x in box α β, fderiv ℝ V x v ^ 2 := by
    have := hsb_trans hα hV h0 v
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal (hsb_on_box hα hf)
        (Eventually.of_forall fun _ => sq_nonneg _), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul zero_le_two] at this
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg zero_le_two (integral_nonneg fun _ => sq_nonneg _))).1 this
  have hvi : ∀ i, v i ^ 2 ≤ ((1 / 2 : ℝ) ^ j) ^ 2 := fun i => by
    rw [sq_le_sq, abs_of_pos (a := (1 / 2 : ℝ) ^ j) (by positivity), abs_div,
      abs_of_pos (a := (2 : ℝ) ^ m) (by positivity), div_le_iff₀ (by positivity)]
    have : (|z i| : ℝ) ≤ 2 ^ (m - j) := by exact_mod_cast hz i
    refine this.trans (le_of_eq ?_)
    rw [one_div, inv_pow, pow_sub₀ _ two_ne_zero hj, mul_comm]
  have h2 : ∫ x in box α β, fderiv ℝ V x v ^ 2 ≤
      d * ((1 / 2) ^ j) ^ 2 * ∫ x in box α β, ∑ i, pd i V x ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono (hsb_on_box hα hf) ((hsb_on_box hα (continuousOn_finsetSum _ fun i _ =>
      (hsb_pd_cont hV i).pow 2)).const_mul _) fun x => ?_
    simp only [hsb_fderiv]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    refine (Finset.sum_le_sum fun i _ => hvi i).trans (le_of_eq ?_)
    simp
  calc _ = ∑ I ∈ S, hsb_U m (fun x => w (x + v) - w x) (κ I) ^ 2 := by
        simp_rw [hsb_U_shift m hw]
        rfl
    _ ≤ ∑ I ∈ S, ((2 : ℝ) ^ m) ^ d * ∫ x in hsb_q m (κ I), (w (x + v) - w x) ^ 2 :=
        Finset.sum_le_sum fun I _ => hsb_U_sq (hc'.integrable_of_hasCompactSupport hs') hi _
    _ ≤ ((2 : ℝ) ^ m) ^ d * ∫ x, (w (x + v) - w x) ^ 2 := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hsb_sum_le hκ hi fun _ => sq_nonneg _) (by positivity)
    _ ≤ ((2 : ℝ) ^ m) ^ d * (2 * (d * ((1 / 2) ^ j) ^ 2 *
          ∫ x in box α β, ∑ i, pd i V x ^ 2)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 zero_le_two))
          (by positivity)
    _ = _ := by ring

end box

end

section

/-! Distance to coarse averages in terms of the energy. -/

variable {d : ℕ} {α β : E d}

private theorem hsb_pairs {m j : ℕ} (U : (Fin d → ℤ) → ℝ) (I : Fin d → Fin (4 ^ m)) :
    ∑ J : Fin d → Fin (4 ^ m) with ∀ i, (J i : ℕ) / 2 ^ (m - j) = (I i : ℕ) / 2 ^ (m - j),
        (U (hsb_c J) - U (hsb_c I)) ^ 2 ≤
      ∑ z ∈ Fintype.piFinset fun _ : Fin d => Finset.Ioo (-2 ^ (m - j) : ℤ) (2 ^ (m - j)),
        (U (hsb_c I + z) - U (hsb_c I)) ^ 2 := by
  classical
  have hinj : Function.Injective fun J : Fin d → Fin (4 ^ m) => hsb_c J - hsb_c I :=
    fun J J' h => hsb_c_inj (sub_left_injective h)
  have h1 : ∀ J : Fin d → Fin (4 ^ m), (U (hsb_c J) - U (hsb_c I)) ^ 2 =
      (fun z => (U (hsb_c I + z) - U (hsb_c I)) ^ 2) (hsb_c J - hsb_c I) := fun J => by
    simp
  rw [Finset.sum_congr rfl fun J _ => h1 J, ← Finset.sum_image (g := fun J => hsb_c J - hsb_c I)
    (f := fun z => (U (hsb_c I + z) - U (hsb_c I)) ^ 2) hinj.injOn]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
  intro z hz
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hz
  rw [Fintype.mem_piFinset]
  intro i
  have h2 := (Finset.mem_filter.1 hJ).2 i
  have hL := Nat.two_pow_pos (m - j)
  have h3 := Nat.div_add_mod (J i : ℕ) (2 ^ (m - j))
  have h4 := Nat.div_add_mod (I i : ℕ) (2 ^ (m - j))
  have h5 := Nat.mod_lt (J i : ℕ) hL
  have h6 := Nat.mod_lt (I i : ℕ) hL
  rw [h2] at h3
  have h7 : (2 ^ (m - j) : ℤ) = ((2 ^ (m - j) : ℕ) : ℤ) := by push_cast; rfl
  simp only [Finset.mem_Ioo, Pi.sub_apply, hsb_c, h7]
  generalize 2 ^ (m - j) * ((I i : ℕ) / 2 ^ (m - j)) = a at *
  omega

private theorem hsb_poinc (hα : ∀ i, 0 < α i) {V : E d → ℝ} (hV : ContDiffOn ℝ 1 V (orthant d))
    (h0 : ∀ y ∈ frontier (box α β), V y = 0) {m j : ℕ} (hj : j ≤ m)
    {u : (Fin d → Fin (4 ^ m)) → ℝ}
    (hu : ∀ I, u I = ((2 : ℝ) ^ m) ^ d * ∫ x in cube m I ∩ box α β, V x) :
    ∑ I, ((u - (hsb_F d m j).mulVec u) I) ^ 2 ≤
      ((2 : ℝ) ^ m) ^ d * ((1 / 2) ^ j) ^ 2 * (2 ^ (d + 1) * d *
        (∫ x in box α β, ∑ i, pd i V x ^ 2) + ∫ x in box α β, ‖x‖ * V x ^ 2) ∧
    ∑ I, u I ^ 2 ≤ ((2 : ℝ) ^ m) ^ d * ∫ x in box α β, V x ^ 2 := by
  classical
  have hO := (hsb_open_box α β).measurableSet
  set w := (box α β).indicator V with hwdef
  have hc : Continuous w := hsb_w_cont hα hV h0
  have hs : HasCompactSupport w := hsb_w_supp
  have hw : Integrable w := hc.integrable_of_hasCompactSupport hs
  have hs2 : HasCompactSupport fun x => w x ^ 2 :=
    hs.comp_left (g := fun s : ℝ => s ^ 2) (by simp)
  have hw2 : Integrable fun x => w x ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hs2
  have hw3 : Integrable fun x => ‖x‖ * w x ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (hs2.mul_left (f := fun x => ‖x‖))
  have hU : ∀ I, u I = hsb_U m w (hsb_c I) := fun I => by
    rw [hu, hsb_U, hwdef, setIntegral_indicator hO, hsb_cube]
  have e2 : ∫ x, w x ^ 2 = ∫ x in box α β, V x ^ 2 := by
    rw [← integral_indicator hO]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ box α β <;> simp [w, hx]
  have e3 : ∫ x, ‖x‖ * w x ^ 2 = ∫ x in box α β, ‖x‖ * V x ^ 2 := by
    rw [← integral_indicator hO]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ box α β <;> simp [w, hx]
  have hN : (0 : ℝ) < ((2 : ℝ) ^ m) ^ d := by positivity
  refine ⟨(hsb_sub hj u).trans ?_, ?_⟩
  · set P := ∫ x in box α β, ∑ i, pd i V x ^ 2
    have hP : 0 ≤ P := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have t1 : ∑ I with ¬ ∀ i, (I i : ℕ) / 2 ^ (m - j) < 8 ^ j, u I ^ 2 ≤
        ((2 : ℝ) ^ m) ^ d * ((1 / 2) ^ j) ^ 2 * ∫ x in box α β, ‖x‖ * V x ^ 2 := by
      rw [← e3]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsb_sum_le (S := Finset.univ.filter
        fun I : Fin d → Fin (4 ^ m) => ¬ ∀ i, (I i : ℕ) / 2 ^ (m - j) < 8 ^ j) (m := m) hsb_c_inj
        hw3 fun x => by positivity) (by positivity))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun I hI => ?_
      obtain ⟨i, hi⟩ := not_forall.1 (Finset.mem_filter.1 hI).2
      rw [not_lt, Nat.le_div_iff_mul_le (Nat.two_pow_pos _)] at hi
      rw [hU, mul_assoc]
      refine (hsb_U_sq hw hw2 _).trans (mul_le_mul_of_nonneg_left ?_ hN.le)
      rw [← integral_const_mul]
      refine setIntegral_mono_on hw2.integrableOn (hw3.const_mul _).integrableOn
        (hsb_q_meas _ _) fun x hx => ?_
      rw [← mul_assoc]
      refine le_mul_of_one_le_left (sq_nonneg _) ?_
      have h1 : (4 : ℝ) ^ j ≤ ‖x‖ := by
        refine le_trans ?_ ((hx i trivial).1.trans ((le_abs_self _).trans (norm_le_pi_norm x i)))
        rw [le_div_iff₀ (by positivity)]
        have h2 : ((8 : ℝ) ^ j * 2 ^ (m - j)) ≤ (I i : ℕ) := by exact_mod_cast hi
        refine (le_of_eq ?_).trans h2
        rw [show (8 : ℝ) = 4 * 2 by norm_num, mul_pow, mul_assoc, ← pow_add,
          Nat.add_sub_cancel' hj]
      calc (1 : ℝ) = ((1 / 2) ^ j) ^ 2 * 4 ^ j := by
            rw [← pow_mul, mul_comm j, pow_mul, ← mul_pow]
            norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    have t2 : (((2 : ℝ) ^ (m - j)) ^ d)⁻¹ * ∑ I, ∑ J with ∀ i, (J i : ℕ) / 2 ^ (m - j) =
        (I i : ℕ) / 2 ^ (m - j), (u J - u I) ^ 2 ≤
        ((2 : ℝ) ^ m) ^ d * ((1 / 2) ^ j) ^ 2 * (2 ^ (d + 1) * d * P) := by
      set Z := Fintype.piFinset fun _ : Fin d =>
        Finset.Ioo (-2 ^ (m - j) : ℤ) (2 ^ (m - j)) with hZ
      have hcard : (Z.card : ℝ) ≤ 2 ^ d * ((2 : ℝ) ^ (m - j)) ^ d := by
        rw [hZ, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Int.card_Ioo, ← mul_pow]
        push_cast
        refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
        have : ((2 ^ (m - j) - -2 ^ (m - j) - 1 : ℤ).toNat : ℤ) ≤ 2 * 2 ^ (m - j) := by
          have := pow_pos (two_pos (α := ℤ)) (m - j)
          rw [Int.toNat_of_nonneg (by linarith)]
          linarith
        exact_mod_cast this
      have h1 : ∑ I, ∑ J with ∀ i, (J i : ℕ) / 2 ^ (m - j) = (I i : ℕ) / 2 ^ (m - j),
          (u J - u I) ^ 2 ≤ Z.card * (((2 : ℝ) ^ m) ^ d * ((1 / 2) ^ j) ^ 2 * (2 * d * P)) := by
        simp only [hU]
        refine (Finset.sum_le_sum fun I _ => hsb_pairs (hsb_U m w) I).trans ?_
        rw [Finset.sum_comm, ← nsmul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun z hz => ?_
        refine hsb_shift_sum hα hV h0 hj hsb_c_inj fun i => ?_
        have := Finset.mem_Ioo.1 (Fintype.mem_piFinset.1 hz i)
        exact (abs_lt.2 this).le
      refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hcard
        (by positivity))) (by positivity)).trans (le_of_eq ?_)
      field_simp
      ring
    linarith
  · simp only [hU]
    rw [← e2]
    refine (Finset.sum_le_sum fun I _ => hsb_U_sq hw hw2 _).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsb_sum_le hsb_c_inj hw2 fun _ => sq_nonneg _) hN.le

end

section

/-! Energy identities on a box, by the divergence theorem. -/

variable {d : ℕ}

private theorem ene_open : IsOpen (orthant d) := by
  have : orthant d = Set.pi univ fun _ => Ioi 0 := by ext x; simp [orthant]
  rw [this]
  exact isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi

private theorem ene_Icc {α β : E d} (hα : ∀ i, 0 < α i) : Icc α β ⊆ orthant d :=
  fun _ hx i => (hα i).trans_le (hx.1 i)

private theorem ene_box {α β : E d} : box α β ⊆ Icc α β :=
  fun _ hx => ⟨fun i => (hx i trivial).1.le, fun i => (hx i trivial).2.le⟩

private theorem ene_frontier {α β x : E d} (hαβ : ∀ i, α i < β i) (hx : x ∈ Icc α β) {i : Fin d}
    (hi : x i = α i ∨ x i = β i) : x ∈ frontier (box α β) := by
  have ho : IsOpen (box α β) := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  rw [ho.frontier_eq, box, closure_pi_set]
  refine ⟨fun j _ => ?_, fun h => ?_⟩
  · exact (closure_Ioo (hαβ j).ne).ge ⟨hx.1 j, hx.2 j⟩
  · have := h i trivial
    rcases hi with hi | hi
    · exact this.1.ne' hi
    · exact this.2.ne hi

private theorem ene_int {α β : E d} (hα : ∀ i, 0 < α i) {g : E d → ℝ}
    (hg : ContinuousOn g (orthant d)) : IntegrableOn g (Icc α β) :=
  (hg.mono (ene_Icc hα)).integrableOn_compact isCompact_Icc

private theorem ene_pd_cont {g : E d → ℝ} (hg : ContDiffOn ℝ 1 g (orthant d)) (i : Fin d) :
    ContinuousOn (pd i g) (orthant d) :=
  (hg.continuousOn_fderiv_of_isOpen ene_open le_rfl).clm_apply continuousOn_const

private theorem ene_div {α β : E d} (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i) {F : Fin d → E d → ℝ}
    (hF : ∀ i, ContDiffOn ℝ 1 (F i) (orthant d))
    (h0 : ∀ i, ∀ x ∈ frontier (box α β), F i x = 0) :
    ∫ x in box α β, ∑ i, pd i (F i) x = 0 := by
  rw [box, volume_pi, setIntegral_congr_set Measure.univ_pi_Ioo_ae_eq_Icc]
  cases d with
  | zero => simp
  | succ n =>
    refine (integral_divergence_of_hasFDerivAt_off_countable' α β (fun i => (hαβ i).le) F
      (fun i => fderiv ℝ (F i)) ∅ countable_empty
      (fun i => (hF i).continuousOn.mono (ene_Icc hα)) (fun x hx i => ?_)
      (ene_int hα (continuousOn_finsetSum _ fun i _ => ene_pd_cont (hF i) i))).trans ?_
    · exact (((hF i).contDiffAt (ene_open.mem_nhds (ene_Icc hα (ene_box hx.1)))).differentiableAt
        one_ne_zero).hasFDerivAt
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [setIntegral_eq_zero_of_forall_eq_zero, setIntegral_eq_zero_of_forall_eq_zero, sub_zero]
      · exact fun x hx => h0 i _ (ene_frontier hαβ (i := i)
          (Fin.insertNth_mem_Icc.2 ⟨left_mem_Icc.2 (hαβ i).le, hx⟩) (by simp))
      · exact fun x hx => h0 i _ (ene_frontier hαβ (i := i)
          (Fin.insertNth_mem_Icc.2 ⟨right_mem_Icc.2 (hαβ i).le, hx⟩) (by simp))

private theorem ene_eq {α β : E d} (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i) {F : Fin d → E d → ℝ}
    (hF : ∀ i, ContDiffOn ℝ 1 (F i) (orthant d))
    (h0 : ∀ i, ∀ x ∈ frontier (box α β), F i x = 0) {A B : E d → ℝ}
    (hB : ContinuousOn B (orthant d))
    (h : ∀ x ∈ orthant d, A x = B x + ∑ i, pd i (F i) x) :
    ∫ x in box α β, A x = ∫ x in box α β, B x := by
  have hm : MeasurableSet (box α β) := .univ_pi fun _ => measurableSet_Ioo
  rw [setIntegral_congr_fun hm fun x hx => h x (ene_Icc hα (ene_box hx)),
    integral_add ((ene_int hα hB).mono_set ene_box)
      ((ene_int hα (continuousOn_finsetSum _ fun i _ => ene_pd_cont (hF i) i)).mono_set ene_box),
    ene_div hα hαβ hF h0, add_zero]

private theorem ene_mul {f g : E d → ℝ} {x : E d} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin d) :
    pd i (fun y => f y * g y) x = f x * pd i g x + g x * pd i f x := by
  simp [pd, fderiv_fun_mul hf hg]

private theorem ene_add {f g : E d → ℝ} {x : E d} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin d) :
    pd i (fun y => f y + g y) x = pd i f x + pd i g x := by
  simp [pd, fderiv_fun_add hf hg]

private theorem ene_sub {f g : E d → ℝ} {x : E d} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin d) :
    pd i (fun y => f y - g y) x = pd i f x - pd i g x := by
  simp [pd, fderiv_fun_sub hf hg]

private theorem ene_exp {Θ : E d → ℝ} {x : E d} (h : DifferentiableAt ℝ Θ x) (i : Fin d) :
    pd i (fun y => Real.exp (-Θ y)) x = -(Real.exp (-Θ x) * pd i Θ x) := by
  simp [pd, fderiv_exp h.fun_neg]

private theorem ene_exp2 (a : ℝ) : Real.exp (-2 * a) = Real.exp (-a) ^ 2 := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem ene_at {g : E d → ℝ} (hg : ContDiffOn ℝ 1 g (orthant d)) {x : E d}
    (hx : x ∈ orthant d) : DifferentiableAt ℝ g x :=
  (hg.contDiffAt (ene_open.mem_nhds hx)).differentiableAt one_ne_zero

private theorem ene_SS {α β : E d} {f : E d → ℝ} (hf : f ∈ SS α β) :
    ContDiffOn ℝ 1 f (orthant d) ∧ ∀ i, ContDiffOn ℝ 1 (pd i f) (orthant d) :=
  ⟨((SS_contDiff hf).of_le (by simp)).contDiffOn, fun _ =>
    (((SS_contDiff hf).fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).contDiffOn⟩

variable {c : E d → E d}

/-- Energy identity after conjugation with `exp Θ`. -/
private theorem energy (hc : ContDiffOn ℝ 1 c (orthant d)) {Θ : E d → ℝ}
    (hΘ : ContDiffOn ℝ 2 Θ (orthant d)) {α β : E d} (hα : ∀ i, 0 < α i)
    (hαβ : ∀ i, α i < β i) {f : E d → ℝ} (hf : f ∈ SS α β) (l : ℝ) :
    ∫ x in box α β, Real.exp (-2 * Θ x) * (f x * (l * f x - LL c f x)) =
      ∫ x in box α β, ((∑ i, (pd i (fun y => Real.exp (-Θ y) * f y) x) ^ 2 / 2) +
        (Wth c Θ x + l) * (Real.exp (-Θ x) * f x) ^ 2) := by
  have hT := hΘ.of_le one_le_two
  have hE : ContDiffOn ℝ 1 (fun y => Real.exp (-Θ y)) (orthant d) := hT.neg.exp
  obtain ⟨hf1, hp⟩ := ene_SS hf
  have hci (i) : ContDiffOn ℝ 1 (fun y => c y i) (orthant d) := contDiffOn_pi.1 hc i
  have hcf (i) := (hci i).mul hf1
  have hG (i) := (hp i).add (hcf i)
  have hH (i) := hE.mul (hf1.mul (hG i))
  refine ene_eq hα hαβ (F := fun i y => (-(1 / 2) : ℝ) * (Real.exp (-Θ y) *
    (Real.exp (-Θ y) * (f y * (pd i f y + c y i * f y)))))
    (fun i => contDiffOn_const.mul (hE.mul (hH i)))
    (fun i x hx => by simp [SS_zero hαβ hf hx]) ?_ fun x hx => ?_
  · have hW : ContinuousOn (Wth c Θ) (orthant d) := continuousOn_finsetSum _ fun i _ =>
      (((ene_pd_cont (hci i) i).div_const 2).sub (((ene_pd_cont hT i).pow 2).div_const 2)).sub
        ((hci i).continuousOn.mul (ene_pd_cont hT i))
    exact (continuousOn_finsetSum _ fun i _ =>
      ((ene_pd_cont (hE.mul hf1) i).pow 2).div_const 2).add
        ((hW.add continuousOn_const).mul ((hE.mul hf1).continuousOn.pow 2))
  · have key (i : Fin d) : Real.exp (-Θ x) ^ 2 * f x *
        -(pd i (pd i f) x / 2 + c x i * pd i f x) =
        (pd i (fun y => Real.exp (-Θ y) * f y) x) ^ 2 / 2 +
        (pd i (fun y => c y i) x / 2 - (pd i Θ x) ^ 2 / 2 - c x i * pd i Θ x) *
          (Real.exp (-Θ x) * f x) ^ 2 +
        pd i (fun y => (-(1 / 2) : ℝ) * (Real.exp (-Θ y) *
          (Real.exp (-Θ y) * (f y * (pd i f y + c y i * f y))))) x := by
      have hcst : pd i (fun _ => (-(1 / 2) : ℝ)) x = 0 := by simp [pd]
      rw [ene_mul (differentiableAt_const _) (ene_at (hE.mul (hH i)) hx), hcst,
        ene_mul (ene_at hE hx) (ene_at (hH i) hx),
        ene_mul (ene_at hE hx) (ene_at (hf1.mul (hG i)) hx),
        ene_mul (ene_at hf1 hx) (ene_at (hG i) hx),
        ene_add (ene_at (hp i) hx) (ene_at (hcf i) hx),
        ene_mul (ene_at (hci i) hx) (ene_at hf1 hx), ene_mul (ene_at hE hx) (ene_at hf1 hx),
        ene_exp (ene_at hT hx)]
      ring
    have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => key i
    rw [← Finset.mul_sum, Finset.sum_neg_distrib] at h
    rw [ene_exp2, LL, Wth, add_mul, Finset.sum_mul]
    simp only [Finset.sum_add_distrib] at h ⊢
    linear_combination h

/-- The antisymmetric part of the form. -/
private theorem energy_anti (hc : ContDiffOn ℝ 1 c (orthant d)) {Θ : E d → ℝ}
    (hΘ : ContDiffOn ℝ 2 Θ (orthant d)) {α β : E d} (hα : ∀ i, 0 < α i)
    (hαβ : ∀ i, α i < β i) {f g : E d → ℝ} (hf : f ∈ SS α β) (hg : g ∈ SS α β) (l : ℝ) :
    ∫ x in box α β, Real.exp (-2 * Θ x) *
        (g x * (l * f x - LL c f x) - f x * (l * g x - LL c g x)) =
      ∫ x in box α β, ∑ i, (c x i + pd i Θ x) *
        (Real.exp (-Θ x) * f x * pd i (fun y => Real.exp (-Θ y) * g y) x -
          Real.exp (-Θ x) * g x * pd i (fun y => Real.exp (-Θ y) * f y) x) := by
  have hT := hΘ.of_le one_le_two
  have hE : ContDiffOn ℝ 1 (fun y => Real.exp (-Θ y)) (orthant d) := hT.neg.exp
  obtain ⟨hf1, hp⟩ := ene_SS hf
  obtain ⟨hg1, hq⟩ := ene_SS hg
  have hci (i) : ContDiffOn ℝ 1 (fun y => c y i) (orthant d) := contDiffOn_pi.1 hc i
  have hG (i) := (hf1.mul (hq i)).sub (hg1.mul (hp i))
  have hH (i) := hE.mul (hG i)
  refine ene_eq hα hαβ (F := fun i y => (1 / 2 : ℝ) * (Real.exp (-Θ y) *
    (Real.exp (-Θ y) * (f y * pd i g y - g y * pd i f y))))
    (fun i => contDiffOn_const.mul (hE.mul (hH i)))
    (fun i x hx => by simp [SS_zero hαβ hf hx, SS_zero hαβ hg hx]) ?_ fun x hx => ?_
  · exact continuousOn_finsetSum _ fun i _ =>
      ((hci i).continuousOn.add (ene_pd_cont hT i)).mul
        (((hE.mul hf1).continuousOn.mul (ene_pd_cont (hE.mul hg1) i)).sub
          ((hE.mul hg1).continuousOn.mul (ene_pd_cont (hE.mul hf1) i)))
  · rw [ene_exp2, LL, LL, ← Finset.sum_add_distrib, show ∀ a b : ℝ, g x * (l * f x - a) -
      f x * (l * g x - b) = f x * b - g x * a by intros; ring, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcst : pd i (fun _ => (1 / 2 : ℝ)) x = 0 := by simp [pd]
    rw [ene_mul (differentiableAt_const _) (ene_at (hE.mul (hH i)) hx), hcst,
      ene_mul (ene_at hE hx) (ene_at (hH i) hx),
      ene_mul (ene_at hE hx) (ene_at (hG i) hx),
      ene_sub (ene_at (hf1.mul (hq i)) hx) (ene_at (hg1.mul (hp i)) hx),
      ene_mul (ene_at hf1 hx) (ene_at (hq i) hx), ene_mul (ene_at hg1 hx) (ene_at (hp i) hx),
      ene_mul (ene_at hE hx) (ene_at hf1 hx), ene_mul (ene_at hE hx) (ene_at hg1 hx),
      ene_exp (ene_at hT hx)]
    ring

end

section

/-! The energy bound for sine functions and linearity of the generator. -/

variable {d : ℕ} {α β : E d}

private theorem hsb_pd_smooth {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (pd i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem hsb_pd_sum {ι : Type*} [Fintype ι] {f : ι → E d → ℝ} (hf : ∀ J, ContDiff ℝ ∞ (f J))
    (g : ι → ℝ) (i : Fin d) :
    pd i (fun x => ∑ J, g J * f J x) = fun x => ∑ J, g J * pd i (f J) x := by
  ext x
  have hd : ∀ J, DifferentiableAt ℝ (f J) x := fun J => (hf J).differentiable (by simp) x
  simp only [pd]
  rw [fderiv_fun_sum fun J _ => (hd J).const_mul _]
  simp [fderiv_const_mul (hd _)]

private theorem hsb_LL_sum {ι : Type*} [Fintype ι] {f : ι → E d → ℝ} (hf : ∀ J, ContDiff ℝ ∞ (f J))
    (g : ι → ℝ) (c : E d → E d) (x : E d) :
    LL c (fun x => ∑ J, g J * f J x) x = ∑ J, g J * LL c (f J) x := by
  simp only [LL, hsb_pd_sum hf, hsb_pd_sum fun J => hsb_pd_smooth (hf J) _]
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun i _ => by ring

private theorem hsb_LL_cont {c : E d → E d} (hc : ContinuousOn c (orthant d)) {f : E d → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContinuousOn (LL c f) (orthant d) := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  have h1 := (hsb_pd_smooth hf i).continuous
  have h2 := (hsb_pd_smooth (hsb_pd_smooth hf i) i).continuous
  exact (h2.div_const 2).continuousOn.add ((continuousOn_pi.1 hc i).mul h1.continuousOn)

private theorem hsb_energy {c : E d → E d} (hc : ContDiffOn ℝ 1 c (orthant d)) {Θ : E d → ℝ}
    {c0 C0 : ℝ} (hW : Coer c Θ c0 C0) (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i)
    {f : E d → ℝ} (hf : f ∈ SS α β) {l : ℝ} (hl : C0 + 1 ≤ l) :
    (∫ x in box α β, ∑ i, pd i (fun y => Real.exp (-Θ y) * f y) x ^ 2) +
      2 * c0 * (∫ x in box α β, ‖x‖ * (Real.exp (-Θ x) * f x) ^ 2) +
      ∫ x in box α β, (Real.exp (-Θ x) * f x) ^ 2 ≤
    ∫ x in box α β, (Real.exp (-Θ x) * (l * f x - LL c f x)) ^ 2 := by
  obtain ⟨hΘ, hc0, hW⟩ := hW
  have hO := (hsb_open_box α β).measurableSet
  have hfs := SS_contDiff hf
  have hΘ1 : ContDiffOn ℝ 1 Θ (orthant d) := hΘ.of_le (by norm_num)
  have hV : ContDiffOn ℝ 1 (fun y => Real.exp (-Θ y) * f y) (orthant d) :=
    hΘ1.neg.exp.mul (hfs.of_le (by simp)).contDiffOn
  have hVc := hV.continuousOn
  have hr : ContinuousOn (fun x => Real.exp (-Θ x) * (l * f x - LL c f x)) (orthant d) :=
    hΘ1.neg.exp.continuousOn.mul
      ((hfs.continuous.const_mul l).continuousOn.sub (hsb_LL_cont hc.continuousOn hfs))
  have hP : ContinuousOn (fun x => ∑ i, pd i (fun y => Real.exp (-Θ y) * f y) x ^ 2)
      (orthant d) := continuousOn_finsetSum _ fun i _ => (hsb_pd_cont hV i).pow 2
  have hWc : ContinuousOn (Wth c Θ) (orthant d) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    have h1 := hsb_pd_cont hΘ1 i
    exact (((hsb_pd_cont (contDiffOn_pi.1 hc i) i).div_const 2).sub
      ((h1.pow 2).div_const 2)).sub ((continuousOn_pi.1 hc.continuousOn i).mul h1)
  have hX : ContinuousOn (fun x => ‖x‖ * (Real.exp (-Θ x) * f x) ^ 2) (orthant d) :=
    continuous_norm.continuousOn.mul (hVc.pow 2)
  have iP := hsb_on_box (β := β) hα hP
  have iX := hsb_on_box (β := β) hα hX
  have iY : IntegrableOn (fun x => (Real.exp (-Θ x) * f x) ^ 2) (box α β) :=
    hsb_on_box hα (hVc.pow 2)
  have iR : IntegrableOn (fun x => (Real.exp (-Θ x) * (l * f x - LL c f x)) ^ 2) (box α β) :=
    hsb_on_box hα (hr.pow 2)
  have iS : IntegrableOn (fun x =>
      (∑ i, pd i (fun y => Real.exp (-Θ y) * f y) x ^ 2) / 2 +
        c0 * (‖x‖ * (Real.exp (-Θ x) * f x) ^ 2)) (box α β) :=
    (iP.div_const 2).add (iX.const_mul c0)
  have key := energy hc hΘ hα hαβ hf l
  have h1 : ∫ x in box α β, Real.exp (-2 * Θ x) * (f x * (l * f x - LL c f x)) ≤
      ∫ x in box α β, ((Real.exp (-Θ x) * f x) ^ 2 +
        (Real.exp (-Θ x) * (l * f x - LL c f x)) ^ 2) / 2 := by
    refine setIntegral_mono_on (hsb_on_box hα ?_) ((iY.add iR).div_const 2) hO fun x _ => ?_
    · exact ((continuousOn_const.mul hΘ.continuousOn).rexp).mul (hfs.continuous.continuousOn.mul
        ((hfs.continuous.const_mul l).continuousOn.sub (hsb_LL_cont hc.continuousOn hfs)))
    · rw [show -2 * Θ x = -Θ x + -Θ x by ring, Real.exp_add]
      nlinarith [sq_nonneg (Real.exp (-Θ x) * f x - Real.exp (-Θ x) * (l * f x - LL c f x))]
  have h2 : ∫ x in box α β, ((∑ i, pd i (fun y => Real.exp (-Θ y) * f y) x ^ 2) / 2 +
      c0 * (‖x‖ * (Real.exp (-Θ x) * f x) ^ 2) + (Real.exp (-Θ x) * f x) ^ 2) ≤
      ∫ x in box α β, ((∑ i, (pd i (fun y => Real.exp (-Θ y) * f y) x) ^ 2 / 2) +
        (Wth c Θ x + l) * (Real.exp (-Θ x) * f x) ^ 2) := by
    refine setIntegral_mono_on (iS.add iY)
      (hsb_on_box hα ?_) hO fun x hx => ?_
    · exact (continuousOn_finsetSum _ fun i _ => ((hsb_pd_cont hV i).pow 2).div_const 2).add
        ((hWc.add continuousOn_const).mul (hVc.pow 2))
    · have := hW x (hsb_closure_orthant hα (subset_closure hx))
      rw [← Finset.sum_div]
      nlinarith [sq_nonneg (Real.exp (-Θ x) * f x)]
  rw [integral_div, integral_add iY iR] at h1
  rw [integral_add iS iY,
    integral_add (iP.div_const 2) (iX.const_mul c0), integral_div, integral_const_mul] at h2
  linarith

/-- The two bounds for the averages of `exp (-Θ) f` in terms of the generator image. -/
private theorem hsb_main {c : E d → E d} (hc : ContDiffOn ℝ 1 c (orthant d)) {Θ : E d → ℝ}
    {c0 C0 : ℝ} (hW : Coer c Θ c0 C0) (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i)
    {f : E d → ℝ} (hf : f ∈ SS α β) {l : ℝ} (hl : C0 + 1 ≤ l) {m : ℕ}
    {u : (Fin d → Fin (4 ^ m)) → ℝ}
    (hu : ∀ I, u I = ((2 : ℝ) ^ m) ^ d *
      ∫ x in cube m I ∩ box α β, Real.exp (-Θ x) * f x) :
    (∀ j ≤ m, ∑ I, ((u - (hsb_F d m j).mulVec u) I) ^ 2 ≤
      ((2 : ℝ) ^ m) ^ d * ((1 / 2) ^ j) ^ 2 * ((2 ^ (d + 1) * d + 1 / (2 * c0)) *
        ∫ x in box α β, (Real.exp (-Θ x) * (l * f x - LL c f x)) ^ 2)) ∧
    ∑ I, u I ^ 2 ≤ ((2 : ℝ) ^ m) ^ d *
      ∫ x in box α β, (Real.exp (-Θ x) * (l * f x - LL c f x)) ^ 2 := by
  have hV : ContDiffOn ℝ 1 (fun y => Real.exp (-Θ y) * f y) (orthant d) :=
    (hW.1.of_le (by norm_num)).neg.exp.mul ((SS_contDiff hf).of_le (by simp)).contDiffOn
  have h0 : ∀ y ∈ frontier (box α β), Real.exp (-Θ y) * f y = 0 := fun y hy => by
    rw [SS_zero hαβ hf hy, mul_zero]
  have he := hsb_energy hc hW hα hαβ hf hl
  have hc0 := hW.2.1
  set A := ∫ x in box α β, ∑ i, pd i (fun y => Real.exp (-Θ y) * f y) x ^ 2
  set X := ∫ x in box α β, ‖x‖ * (Real.exp (-Θ x) * f x) ^ 2
  set Y := ∫ x in box α β, (Real.exp (-Θ x) * f x) ^ 2
  set R := ∫ x in box α β, (Real.exp (-Θ x) * (l * f x - LL c f x)) ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hX : 0 ≤ X := integral_nonneg fun _ => by positivity
  have hY : 0 ≤ Y := integral_nonneg fun _ => sq_nonneg _
  have hX' : 0 ≤ 2 * c0 * X := by positivity
  refine ⟨fun j hj => (hsb_poinc hα hV h0 hj hu).1.trans ?_,
    (hsb_poinc hα hV h0 le_rfl hu).2.trans ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) ?_
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end

section

variable {d : ℕ}

private instance app_gau : IsProbabilityMeasure (gau d) := by unfold gau; infer_instance

private theorem app_box_open (α β : E d) : IsOpen (box α β) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

private theorem app_box_sub (α β : E d) : box α β ⊆ Icc α β := fun _ hx =>
  ⟨fun i => (hx i trivial).1.le, fun i => (hx i trivial).2.le⟩

private instance app_box_fin (α β : E d) : IsFiniteMeasure (volume.restrict (box α β)) :=
  ⟨by rw [Measure.restrict_apply_univ]
      exact (measure_mono (app_box_sub α β)).trans_lt isCompact_Icc.measure_lt_top⟩

/-- Sine functions with the same bound are dense in `L¹` of the box. -/
private theorem app_dense {α β : E d} (hαβ : ∀ i, α i < β i) {m : Measure (E d)} [IsFiniteMeasure m]
    {g : E d → ℝ} (hg : Measurable g) {G : ℝ} (hG : 0 ≤ G) (hb : ∀ x ∈ box α β, |g x| ≤ G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ ∈ SS α β, (∀ x ∈ box α β, |φ x| ≤ G) ∧ ∫ x in box α β, |φ x - g x| ∂m ≤ ε := by
  have hO := app_box_open α β
  obtain ⟨K, hKs, hK, hmK⟩ := hO.measurableSet.exists_isCompact_sdiff_lt (μ := m)
    (measure_ne_top _ _) (ε := ENNReal.ofReal (ε / (4 * (G + 1)))) (by positivity)
  obtain ⟨k, hk, hkc, hKk, hks⟩ := exists_compact_closed_between hK hO hKs
  obtain ⟨χ, hχ1, hχ0, -, hχ⟩ := exists_continuous_one_zero_of_isCompact hK
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hKk)
  set g' : E d → ℝ := K.indicator g with hg'
  have hg'b : ∀ x, |g' x| ≤ G := fun x => by
    by_cases hx : x ∈ K
    · simpa [hg', hx] using hb x (hKs hx)
    · simpa [hg', hx] using hG
  have hg'm : Measurable g' := hg.indicator hK.measurableSet
  have hg'i : Integrable g' (m.restrict (box α β)) :=
    .of_bound hg'm.aestronglyMeasurable G (.of_forall hg'b)
  obtain ⟨h, -, hh, hhc, hhi⟩ := hg'i.exists_hasCompactSupport_integral_sub_le
    (show 0 < ε / 4 by positivity)
  set A := m.real (box α β)
  have hA : 0 ≤ A := measureReal_nonneg
  set e := ε / (4 * (A + 1)) with he
  have he0 : 0 < e := by positivity
  set h' : E d → ℝ := fun x => max (-G) (min G (χ x * h x)) with hh'
  have hsupp : Function.support h' ⊆ k := fun x hx => by
    by_contra hxk
    refine hx ?_
    have : χ x = 0 := hχ0 fun hi => hxk (interior_subset hi)
    simp [hh', this, hG]
  have hts : tsupport h' ⊆ k := closure_minimal hsupp hkc
  obtain ⟨ψ, hψ, hψh⟩ := SS_dense hαβ (h := h') (by fun_prop)
    (hk.of_isClosed_subset (isClosed_tsupport _) hts) (hts.trans hks) he0
  have hGe : 0 < G + e := by positivity
  have hh'b : ∀ x, |h' x| ≤ G := fun x => abs_le.2 ⟨le_max_left _ _,
    max_le (by linarith) (min_le_left _ _)⟩
  have hψb : ∀ x ∈ box α β, |ψ x| ≤ G + e := fun x hx => by
    have := abs_sub_abs_le_abs_sub (ψ x) (h' x)
    linarith [hψh x hx, hh'b x]
  have h1 : ∀ x, |h' x - g' x| ≤ |g' x - h x| := fun x => by
    by_cases hx : x ∈ K
    · have h2 := abs_le.1 (hg'b x)
      have h4 : max (-G) (min G (g' x)) = g' x := by
        rw [min_eq_right h2.2, max_eq_right h2.1]
      have h5 := (abs_max_sub_max_le_max (-G) (min G (h x)) (-G) (min G (g' x))).trans
        (max_le_max le_rfl (abs_min_sub_min_le_max G (h x) G (g' x)))
      rw [h4, sub_self, sub_self, abs_zero, max_eq_right (abs_nonneg (h x - g' x)),
        max_eq_right (abs_nonneg (h x - g' x)), abs_sub_comm (h x)] at h5
      simpa [hh', show χ x = 1 from hχ1 hx] using h5
    · have h2 : g' x = 0 := by simp [hg', hx]
      have h3 : |χ x * h x| ≤ |h x| := by
        rw [abs_mul, abs_of_nonneg (hχ x).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hχ x).2
      rw [h2, sub_zero, zero_sub, abs_neg]
      refine le_trans ?_ h3
      simp only [hh']
      rcases le_total 0 (χ x * h x) with h5 | h5
      · rw [max_eq_right (by linarith [le_min hG h5]), abs_of_nonneg (le_min hG h5),
          abs_of_nonneg h5]
        exact min_le_right _ _
      · rw [min_eq_right (h5.trans hG), abs_of_nonpos (max_le (by linarith) h5),
          abs_of_nonpos h5]
        linarith [le_max_right (-G) (χ x * h x)]
  refine ⟨(G / (G + e)) • ψ, (SS α β).smul_mem _ hψ, fun x hx => ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity), div_mul_eq_mul_div]
    exact (div_le_iff₀ hGe).2 (mul_le_mul_of_nonneg_left (hψb x hx) hG)
  have hs : ∀ x ∈ box α β, |((G / (G + e)) • ψ) x - g x| ≤
      2 * e + ‖g' x - h x‖ + (box α β \ K).indicator (fun _ => G) x := fun x hx => by
    have a1 : |((G / (G + e)) • ψ) x - ψ x| ≤ e := by
      have : ((G / (G + e)) • ψ) x - ψ x = -(e / (G + e)) * ψ x := by
        simp only [Pi.smul_apply, smul_eq_mul]; field_simp; ring
      rw [this, abs_mul, abs_neg, abs_of_nonneg (by positivity), div_mul_eq_mul_div]
      exact (div_le_iff₀ hGe).2 (mul_le_mul_of_nonneg_left (hψb x hx) he0.le)
    have a4 : |g' x - g x| ≤ (box α β \ K).indicator (fun _ => G) x := by
      by_cases hxK : x ∈ K
      · simp [hg', hxK]
      · simpa [hg', hxK, hx] using hb x hx
    have t1 := abs_sub_le (((G / (G + e)) • ψ) x) (ψ x) (g x)
    have t2 := abs_sub_le (ψ x) (h' x) (g x)
    have t3 := abs_sub_le (h' x) (g' x) (g x)
    rw [Real.norm_eq_abs]
    linarith [h1 x, hψh x hx]
  have i1 : Integrable (fun x => ‖g' x - h x‖) (m.restrict (box α β)) := (hg'i.sub hhi).norm
  have hD := hO.measurableSet.diff hK.measurableSet
  have i2 : Integrable ((box α β \ K).indicator fun _ => G) (m.restrict (box α β)) :=
    (integrable_const G).indicator hD
  have i3 : Integrable (fun x => 2 * e + ‖g' x - h x‖) (m.restrict (box α β)) :=
    (integrable_const _).add i1
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (i3.add i2)
    (ae_restrict_of_forall_mem hO.measurableSet hs)).trans ?_
  have e1 : A * (2 * e) ≤ ε / 2 := by
    have : e * (4 * (A + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have e2 : m.real (box α β \ K) * G ≤ ε / 4 := by
    have h1 : m.real (box α β \ K) ≤ ε / (4 * (G + 1)) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hmK.le
    have h2 : ε / (4 * (G + 1)) * (4 * (G + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h1 hG, show 0 < ε / (4 * (G + 1)) by positivity]
  simp only [Pi.add_apply]
  rw [integral_add i3 i2, integral_add (integrable_const _) i1, integral_indicator hD,
    Measure.restrict_restrict hD, inter_eq_left.2 sdiff_subset, integral_const, integral_const,
    smul_eq_mul, smul_eq_mul, measureReal_restrict_apply_univ, measureReal_restrict_apply_univ]
  linarith

private theorem app_int {α β : E d} {f : E d → ℝ} (hf : Continuous f) :
    Integrable f (volume.restrict (box α β)) :=
  hf.integrableOn_Icc.mono_set (app_box_sub α β)

private theorem app_lip {F : E d → ℝ} (hF : Differentiable ℝ F) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i z, |pd i F z| ≤ D) (x y : E d) : |F y - F x| ≤ d * D * ‖y - x‖ := by
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => hF z)
    (fun z _ => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_) trivial trivial
  have h1 : fderiv ℝ F z v = ∑ i, v i * pd i F z := by
    conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
    simp [pd]
  rw [h1]
  refine (norm_sum_le_of_le _ fun i _ => (?_ : _ ≤ D * ‖v‖)).trans (by simp [mul_assoc])
  rw [norm_mul, mul_comm]
  exact mul_le_mul (h i z) (norm_le_pi_norm v i) (norm_nonneg _) hD

private theorem app_heat_le {α β : E d} (hαβ : ∀ i, α i < β i) {f : E d → ℝ} (hf : f ∈ SS α β)
    {M : ℝ}
    (hM : ∀ x ∈ box α β, |f x| ≤ M) (t : ℝ) (x : E d) : |heat t f x| ≤ M := by
  simpa [heat] using norm_integral_le_of_norm_le_const (μ := gau d) (f := fun y => f (x + √t • y))
    (.of_forall fun y => SS_bound hαβ hf hM (x + √t • y))

/-- The heat operator maps small mean to small value. -/
private theorem app_heat_small {α β : E d} (hαβ : ∀ i, α i < β i) {t : ℝ} (ht : 0 < t) {M : ℝ}
    (hM : 0 ≤ M) {x : E d} (hx : x ∈ box α β) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f ∈ SS α β, (∀ y ∈ box α β, |f y| ≤ M) →
      ∫ y in box α β, |f y| ≤ δ → |heat t f x| ≤ ε := by
  have hO := app_box_open α β
  obtain ⟨r₀, hr₀, hb₀⟩ := Metric.isOpen_iff.1 hO x hx
  set D := d * (M / √t) with hDdef
  have hD : 0 ≤ D := by positivity
  set r := min r₀ (ε / (3 * (D + 1))) with hr
  have hr0 : 0 < r := by positivity
  have hB : Metric.ball x r ⊆ box α β := (Metric.ball_subset_ball (min_le_left _ _)).trans hb₀
  have hDr : D * r ≤ ε / 3 := by
    have h1 : r ≤ ε / (3 * (D + 1)) := min_le_right _ _
    have h2 : ε / (3 * (D + 1)) * (3 * (D + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 hD, show 0 < ε / (3 * (D + 1)) by positivity]
  set V := volume.real (Metric.ball x r) with hVdef
  have hV : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ hr0).ne'
    measure_ball_lt_top.ne
  set I : E d → ℝ := (Metric.ball x r).indicator fun _ => 1 with hI
  have hIm : Measurable I := measurable_const.indicator measurableSet_ball
  obtain ⟨ψ, hψ, hψ1, hψI⟩ := app_dense hαβ (m := volume.restrict (box α β)) hIm zero_le_one
    (fun y _ => by by_cases hy : y ∈ Metric.ball x r <;> simp [hI, hy])
    (show 0 < ε * V / (3 * (M + 1)) by positivity)
  rw [Measure.restrict_restrict hO.measurableSet, inter_self] at hψI
  refine ⟨ε * V / 3, by positivity, fun f hf hfM hfδ => ?_⟩
  set F := heat t f with hF
  have hFS : F ∈ SS α β := heat_mem hf ht.le
  have hFc := (SS_contDiff hFS).continuous
  have hψc := (SS_contDiff hψ).continuous
  have iI : Integrable I (volume.restrict (box α β)) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_ball
  have a1 : |∫ y in box α β, F y * ψ y| ≤ ε * V / 3 := by
    rw [← heat_symm hαβ hf hψ ht.le]
    refine (abs_integral_le_integral_abs).trans (le_trans ?_ hfδ)
    refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      (app_int (SS_contDiff hf).continuous.abs) (.of_forall fun y => ?_)
    simpa [abs_mul] using
      mul_le_mul_of_nonneg_left (app_heat_le hαβ hψ hψ1 t y) (abs_nonneg (f y))
  have a2 : |∫ y in box α β, F y * (I y - ψ y)| ≤ ε * V / 3 := by
    refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
      (g := fun y => M * |ψ y - I y|) (.of_forall fun _ => abs_nonneg _)
      (((app_int hψc).sub iI).abs.const_mul M) (.of_forall fun y => ?_)).trans ?_)
    · simp only [abs_mul, abs_sub_comm (I y)]
      exact mul_le_mul_of_nonneg_right (app_heat_le hαβ hf hfM t y) (abs_nonneg _)
    · rw [integral_const_mul]
      have h2 : ε * V / (3 * (M + 1)) * (3 * (M + 1)) = ε * V := div_mul_cancel₀ _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hψI hM, show 0 < ε * V / (3 * (M + 1)) by positivity]
  have a3 : |∫ y in Metric.ball x r, (F y - F x)| ≤ ε / 3 * V := by
    refine norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Metric.ball x r)
      (f := fun y => F y - F x) measure_ball_lt_top fun y hy => ?_
    refine (app_lip ((SS_contDiff hFS).differentiable (by simp)) (by positivity)
      (fun i z => heat_grad hαβ hf ht hfM i z) x y).trans (le_trans ?_ hDr)
    exact mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hy).le hD
  have a4 : ∫ y in Metric.ball x r, F y = (∫ y in box α β, F y * ψ y) +
      ∫ y in box α β, F y * (I y - ψ y) := by
    have hbd : ∀ᵐ y ∂volume.restrict (box α β), ‖F y‖ ≤ M :=
      .of_forall fun y => app_heat_le hαβ hf hfM t y
    have j2 : Integrable (fun y => F y * (I y - ψ y)) (volume.restrict (box α β)) :=
      (iI.sub (app_int hψc)).bdd_mul hFc.aestronglyMeasurable hbd
    rw [← integral_add ((app_int hψc).bdd_mul hFc.aestronglyMeasurable hbd) j2,
      ← inter_eq_left.2 hB, ← Measure.restrict_restrict measurableSet_ball,
      ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : y ∈ Metric.ball x r
    · simp only [hI, indicator_of_mem hy]; ring
    · simp only [hI, indicator_of_notMem hy]; ring
  have iF : IntegrableOn F (Metric.ball x r) := (app_int hFc).mono_measure
    (Measure.restrict_mono hB le_rfl)
  rw [integral_sub iF (integrableOn_const measure_ball_lt_top.ne), setIntegral_const,
    smul_eq_mul, a4] at a3
  rw [abs_le] at a1 a2 a3 ⊢
  constructor <;> nlinarith

section

variable {c : E d → E d} {p : ℝ → E d → Measure (E d)}
  {q : E d → E d → ℝ → E d → Measure (E d)}

private theorem app_mass (K : KD d c p q) {α β : E d} (hα : ∀ i, 0 < α i) (t : ℝ) (x : E d) :
    q α β t x univ ≤ 1 := (K.q_le α β hα t x univ).trans (K.p_le t x)

private theorem app_fin (K : KD d c p q) {α β : E d} (hα : ∀ i, 0 < α i) (t : ℝ) (x : E d) :
    IsFiniteMeasure (q α β t x) := ⟨(app_mass K hα t x).trans_lt ENNReal.one_lt_top⟩

private theorem app_restrict (K : KD d c p q) (α β : E d) (t : ℝ) (x : E d) :
    (q α β t x).restrict (box α β) = q α β t x :=
  Measure.restrict_eq_self_of_ae_mem (K.q_supp α β t x)

/-- The killed kernels do not charge null sets at positive times. -/
private theorem app_null (K : KD d c p q) {α β : E d} (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i)
    {N : Set (E d)} (hN : MeasurableSet N) (h0 : volume N = 0) {t : ℝ} (ht : 0 < t) (x : E d) :
    q α β t x N = 0 := by
  have hO := app_box_open α β
  obtain ⟨C, hC, hq⟩ := q_short K hα hαβ
  have h1 : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y, q α β s y N ≤ ENNReal.ofReal (C * √s) := by
    intro s hs y
    by_cases hy : y ∈ box α β
    swap
    · simp [K.q_out α β s y hy]
    have := app_fin K hα (β := β) s y
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨δ, hδ, hsm⟩ := app_heat_small hαβ hs.1 zero_le_one hy (half_pos hε)
    set I : E d → ℝ := N.indicator fun _ => 1 with hI
    have hIm : Measurable I := measurable_const.indicator hN
    obtain ⟨φ, hφ, hφ1, hφI⟩ := app_dense hαβ (m := q α β s y + volume.restrict (box α β)) hIm
      zero_le_one (fun z _ => by by_cases hz : z ∈ N <;> simp [hI, hz])
      (show 0 < min δ (ε / 2) by positivity)
    have hφc := (SS_contDiff hφ).continuous
    have iI : ∀ m : Measure (E d), [IsFiniteMeasure m] → Integrable I m := fun m _ =>
      (integrable_const (1 : ℝ)).indicator hN
    have iφ : Integrable φ (q α β s y) := .of_bound hφc.aestronglyMeasurable 1
      (.of_forall fun z => SS_bound hαβ hφ hφ1 z)
    have j1 : Integrable (fun z => |φ z - I z|) (q α β s y) := (iφ.sub (iI _)).abs
    have j2 : Integrable (fun z => |φ z - I z|) (volume.restrict (box α β)) :=
      ((app_int hφc).sub (iI _)).abs
    rw [Measure.restrict_add, app_restrict K, Measure.restrict_restrict hO.measurableSet,
      inter_self, integral_add_measure j1 j2] at hφI
    have b1 : 0 ≤ ∫ z, |φ z - I z| ∂q α β s y := integral_nonneg fun _ => abs_nonneg _
    have b2 : 0 ≤ ∫ z in box α β, |φ z - I z| := integral_nonneg fun _ => abs_nonneg _
    have b3 : ∫ z in box α β, |φ z| = ∫ z in box α β, |φ z - I z| := by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz
      simp [hI, hz]
    have b4 := hsm φ hφ hφ1 (b3 ▸ by linarith [min_le_left δ (ε / 2)])
    have b5 := hq s ⟨hs.1.le, hs.2⟩ y hy φ hφ 1 hφ1
    have b6 := abs_integral_le_integral_abs (f := fun z => φ z - I z) (μ := q α β s y)
    rw [integral_sub iφ (iI _), hI, integral_indicator_const _ hN, ← hI, smul_eq_mul, mul_one]
      at b6
    rw [abs_le] at b4 b5 b6
    linarith [min_le_right δ (ε / 2)]
  have h2 : Tendsto (fun s => ENNReal.ofReal (C * √s)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun s => ENNReal.ofReal (C * √s) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine nonpos_iff_eq_zero.1 (ge_of_tendsto h2 ?_)
  filter_upwards [Ioc_mem_nhdsGT (lt_min zero_lt_one ht)] with s hs
  have h3 := q_semi K hα hαβ (sub_nonneg.2 (hs.2.trans (min_le_right _ _))) hs.1.le x hN
  rw [sub_add_cancel] at h3
  rw [h3]
  refine (lintegral_mono fun y => h1 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ y).trans ?_
  rw [lintegral_const]
  exact mul_le_of_le_one_right' (app_mass K hα _ x)

end

end

section

variable {d : ℕ}

private theorem app_ind {α β : E d} {P : (E d → ℝ) → Prop} (h0 : P 0) (h1 : ∀ k, P (sn α β k))
    (h2 : ∀ a : ℝ, ∀ f ∈ SS α β, ∀ g ∈ SS α β, P f → P g → P (a • f + g)) {f : E d → ℝ}
    (hf : f ∈ SS α β) : P f := by
  refine Submodule.span_induction (p := fun f _ => P f) ?_ h0 ?_ ?_ hf
  · rintro _ ⟨k, rfl⟩
    exact h1 k
  · intro f g hf hg pf pg
    simpa using h2 1 f hf g hg pf pg
  · intro a f hf pf
    simpa using h2 a f hf 0 (zero_mem _) pf h0

private theorem app_pd_smooth {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (pd i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem app_pd_add {f g : E d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a : ℝ)
    (i : Fin d) : pd i (a • f + g) = a • pd i f + pd i g := by
  funext x
  have h1 := (hf.differentiable (by simp)) x
  have h2 := (hg.differentiable (by simp)) x
  simp [pd, fderiv_add (h1.const_smul a) h2, fderiv_const_smul h1]

private theorem app_LL_add (c : E d → E d) {f g : E d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (a : ℝ) (x : E d) :
    LL c (a • f + g) x = a * LL c f x + LL c g x := by
  simp only [LL, app_pd_add hf hg, app_pd_add (app_pd_smooth hf _) (app_pd_smooth hg _),
    Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The resolvent of `½ Δ` on sine functions and the Laplace transform of the gradient. -/
private theorem app_res {α β : E d} {l : ℝ} (hl : 0 < l) {φ : E d → ℝ} (hφ : φ ∈ SS α β) :
    ∃ u ∈ SS α β, (∀ x, l * u x - ∑ i, pd i (pd i u) x / 2 = φ x) ∧ ∀ i x,
      IntegrableOn (fun t => Real.exp (-l * t) * pd i (heat t φ) x) (Ioi 0) ∧
      pd i u x = ∫ t in Ioi (0 : ℝ), Real.exp (-l * t) * pd i (heat t φ) x := by
  refine app_ind (P := fun φ => ∃ u ∈ SS α β, (∀ x, l * u x - ∑ i, pd i (pd i u) x / 2 = φ x) ∧
    ∀ i x, IntegrableOn (fun t => Real.exp (-l * t) * pd i (heat t φ) x) (Ioi 0) ∧
      pd i u x = ∫ t in Ioi (0 : ℝ), Real.exp (-l * t) * pd i (heat t φ) x) ?_ ?_ ?_ hφ
  · have h1 : ∀ t, heat t (0 : E d → ℝ) = 0 := fun t => by funext x; simp [heat]
    have h2 : ∀ i, pd i (0 : E d → ℝ) = 0 := fun i => by funext x; simp [pd]
    exact ⟨0, zero_mem _, by simp [h2], by simp [h1, h2]⟩
  · intro k
    have hS : sn α β k ∈ SS α β := Submodule.subset_span ⟨k, rfl⟩
    have hsm := SS_contDiff hS
    have hlam : 0 ≤ lam α β k := Finset.sum_nonneg fun i _ => by positivity
    set a := l + lam α β k with ha
    have ha0 : 0 < a := by positivity
    have h1 : ∀ b : ℝ, ∀ i, pd i (b • sn α β k) = b • pd i (sn α β k) := fun b i => by
      funext x
      simp [pd, fderiv_const_smul ((hsm.differentiable (by simp)) x)]
    have h2 : ∀ b : ℝ, ∀ i, pd i (b • pd i (sn α β k)) = b • pd i (pd i (sn α β k)) :=
      fun b i => by
        funext x
        simp [pd, fderiv_const_smul (((app_pd_smooth hsm i).differentiable (by simp)) x)]
    refine ⟨a⁻¹ • sn α β k, (SS α β).smul_mem _ hS, fun x => ?_, fun i x => ?_⟩
    · have h3 := lap_sn α β k x
      simp only [h1, h2, Pi.smul_apply, smul_eq_mul, mul_div_assoc, ← Finset.mul_sum, h3]
      rw [ha]
      field_simp
      ring
    · have h3 : EqOn (fun t => Real.exp (-l * t) * pd i (heat t (sn α β k)) x)
          (fun t => Real.exp (-a * t) * pd i (sn α β k) x) (Ioi 0) := fun t ht => by
        have h4 : heat t (sn α β k) = Real.exp (-lam α β k * t) • sn α β k :=
          heat_sn α β k (le_of_lt ht)
        simp only [h4, h1, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Real.exp_add, ha]
        ring_nf
      have h5 : IntegrableOn (fun t => Real.exp (-a * t)) (Ioi 0) :=
        integrableOn_exp_mul_Ioi (by linarith) 0
      refine ⟨(integrableOn_congr_fun h3 measurableSet_Ioi).2 (h5.mul_const _), ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi h3, integral_mul_const,
        integral_exp_mul_Ioi (by linarith), h1]
      simp
  · rintro b f hf g hg ⟨u, hu, hu1, hu2⟩ ⟨v, hv, hv1, hv2⟩
    have su := SS_contDiff hu
    have sv := SS_contDiff hv
    refine ⟨b • u + v, add_mem ((SS α β).smul_mem _ hu) hv, fun x => ?_, fun i x => ?_⟩
    · have : ∀ i, pd i (pd i (b • u + v)) x / 2 =
          b * (pd i (pd i u) x / 2) + pd i (pd i v) x / 2 := fun i => by
        rw [app_pd_add su sv, app_pd_add (app_pd_smooth su i) (app_pd_smooth sv i)]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, ← hu1, ← hv1]
      ring
    · have h3 : EqOn (fun t => Real.exp (-l * t) * pd i (heat t (b • f + g)) x)
          (fun t => b * (Real.exp (-l * t) * pd i (heat t f) x) +
            Real.exp (-l * t) * pd i (heat t g) x) (Ioi 0) := fun t ht => by
        have ht' : 0 ≤ t := le_of_lt ht
        simp only [heat_add hf hg, app_pd_add (SS_contDiff (heat_mem hf ht'))
          (SS_contDiff (heat_mem hg ht')), Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have i1 := (hu2 i x).1.const_mul b
      refine ⟨(integrableOn_congr_fun h3 measurableSet_Ioi).2 (i1.add (hv2 i x).1), ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi h3, integral_add i1 (hv2 i x).1,
        integral_const_mul, ← (hu2 i x).2, ← (hv2 i x).2, app_pd_add su sv]
      rfl

private theorem app_cbd {c : E d → E d} (hc : ContDiffOn ℝ 1 c (orthant d)) {α β : E d}
    (hα : ∀ i, 0 < α i) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ box α β, ∀ i, |c x i| ≤ D := by
  have hs : Icc α β ⊆ orthant d := fun x hx i => (hα i).trans_le (hx.1 i)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn.mono hs)
  exact ⟨max D 0, le_max_right _ _, fun x hx i => (norm_le_pi_norm (c x) i).trans
    ((hD x (app_box_sub α β hx)).trans (le_max_left _ _))⟩

/-- For large `l` the drift is a small perturbation of the resolvent. -/
private theorem app_step1 {c : E d → E d} (hc : ContDiffOn ℝ 1 c (orthant d)) {α β : E d}
    (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, l₀ ≤ l → ∀ G, 0 ≤ G → ∀ φ ∈ SS α β, (∀ x ∈ box α β, |φ x| ≤ G) →
      ∃ u ∈ SS α β, ∀ x ∈ box α β, |φ x - (l * u x - LL c u x)| ≤ 1 / 2 * G := by
  obtain ⟨D, hD, hcD⟩ := app_cbd hc hα (β := β)
  set B := 2 * d * D * √Real.pi + 1 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B ^ 2, by positivity, fun l hl G hG φ hφ hφG => ?_⟩
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl
  obtain ⟨u, hu, hu1, hu2⟩ := app_res hl0 hφ
  have hsl : B ≤ √l := Real.le_sqrt_of_sq_le hl
  have hsl0 : 0 < √l := by positivity
  have hg : ∀ i x, |pd i u x| ≤ G * (√Real.pi / √l) := fun i x => by
    rw [(hu2 i x).2]
    have e1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (by norm_num) hl0
    have e2 : (1 / l) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) = √Real.pi / √l := by
      rw [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one]
      ring
    rw [← e2, ← e1, ← integral_const_mul, ← Real.norm_eq_abs]
    have i1 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1 / 2 - 1) (p := 1) (b := l)
      (by norm_num) one_pos hl0
    simp only [Real.rpow_one, neg_mul] at i1
    refine norm_integral_le_of_norm_le (i1.const_mul G)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => ?_)
    have e3 : t ^ (1 / 2 - 1 : ℝ) = 1 / √t := by
      rw [Real.sqrt_eq_rpow, one_div (t ^ _), ← Real.rpow_neg ht.le]
      norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), e3, neg_mul]
    have := mul_le_mul_of_nonneg_left (heat_grad hαβ hφ ht hφG i x) (Real.exp_pos (-(l * t))).le
    refine this.trans (le_of_eq (by ring))
  refine ⟨u, hu, fun x hx => ?_⟩
  have e1 : φ x - (l * u x - LL c u x) = ∑ i, c x i * pd i u x := by
    rw [← hu1 x, LL, Finset.sum_add_distrib]
    ring
  rw [e1]
  have e2 : ∀ i ∈ Finset.univ, ‖c x i * pd i u x‖ ≤ D * (G * (√Real.pi / √l)) := fun i _ => by
    rw [norm_mul]
    exact mul_le_mul (hcD x hx i) (hg i x) (abs_nonneg _) hD
  refine (norm_sum_le_of_le _ e2).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e3 : d * D * √Real.pi / √l ≤ 1 / 2 := by
    rw [div_le_iff₀ hsl0]
    linarith
  calc d * (D * (G * (√Real.pi / √l))) = d * D * √Real.pi / √l * G := by ring
    _ ≤ 1 / 2 * G := mul_le_mul_of_nonneg_right e3 hG

/-- Iteration of an approximate solution step with contracting remainder. -/
private theorem app_iter {α β : E d} {A : (E d → ℝ) → E d → ℝ}
    (hAm : ∀ f ∈ SS α β, Measurable (A f))
    (hAa : ∀ f ∈ SS α β, ∀ g ∈ SS α β, A (f + g) = A f + A g) {θ C : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ < 1) (hC : 0 ≤ C)
    (step : ∀ G, 0 ≤ G → ∀ g, Measurable g → (∀ x ∈ box α β, |g x| ≤ G) → ∀ ε, 0 < ε →
      ∃ f ∈ SS α β, ∃ g', Measurable g' ∧ (∀ x ∈ box α β, |g' x| ≤ θ * G) ∧
        (∀ x ∈ box α β, |A f x| ≤ C * G) ∧ ∫ x in box α β, |A f x - (g x - g' x)| ≤ ε)
    {G : ℝ} (hG : 0 ≤ G) {g : E d → ℝ} (hg : Measurable g) (hb : ∀ x ∈ box α β, |g x| ≤ G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ SS α β, (∀ x ∈ box α β, |A f x| ≤ C / (1 - θ) * G) ∧
      ∫ x in box α β, |A f x - g x| ≤ ε := by
  have hO := (app_box_open α β).measurableSet
  set V := volume.real (box α β) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  have h1' : 0 < 1 - θ := by linarith
  have hi : ∀ {f : E d → ℝ} {M : ℝ}, Measurable f → (∀ x ∈ box α β, |f x| ≤ M) →
      Integrable f (volume.restrict (box α β)) := fun hf hM =>
    .of_bound hf.aestronglyMeasurable _ (ae_restrict_of_forall_mem hO hM)
  have key : ∀ n : ℕ, ∀ G, 0 ≤ G → ∀ g, Measurable g → (∀ x ∈ box α β, |g x| ≤ G) →
      ∀ ε, 0 < ε → ∃ f ∈ SS α β, (∀ x ∈ box α β, |A f x| ≤ C / (1 - θ) * G) ∧
        ∫ x in box α β, |A f x - g x| ≤ ε + V * (θ ^ n * G) := by
    intro n
    induction n with
    | zero =>
      intro G hG g hg hb ε hε
      have hA0 : A 0 = 0 := by simpa using hAa 0 (zero_mem _) 0 (zero_mem _)
      refine ⟨0, zero_mem _, fun x _ => by simp only [hA0, Pi.zero_apply, abs_zero]; positivity,
        ?_⟩
      have := setIntegral_mono_on (hi hg hb).abs (integrable_const G) hO hb
      simp only [hA0, Pi.zero_apply, zero_sub, abs_neg, pow_zero, one_mul]
      rw [setIntegral_const, smul_eq_mul] at this
      linarith
    | succ n ih =>
      intro G hG g hg hb ε hε
      obtain ⟨f, hf, g', hg', hg'b, hfb, hfi⟩ := step G hG g hg hb (ε / 2) (half_pos hε)
      obtain ⟨u, hu, hub, hui⟩ := ih (θ * G) (by positivity) g' hg' hg'b (ε / 2) (half_pos hε)
      refine ⟨f + u, add_mem hf hu, fun x hx => ?_, ?_⟩
      · rw [hAa f hf u hu, Pi.add_apply]
        refine (abs_add_le _ _).trans ((add_le_add (hfb x hx) (hub x hx)).trans (le_of_eq ?_))
        field_simp
        ring
      · have i1 : Integrable (fun x => |A f x - (g x - g' x)|) (volume.restrict (box α β)) :=
          ((hi (hAm f hf) hfb).sub ((hi hg hb).sub (hi hg' hg'b))).abs
        have i2 : Integrable (fun x => |A u x - g' x|) (volume.restrict (box α β)) :=
          ((hi (hAm u hu) hub).sub (hi hg' hg'b)).abs
        have h3 := integral_mono_of_nonneg (.of_forall fun x => abs_nonneg _) (i1.add i2)
          (.of_forall fun x => (?_ : |A (f + u) x - g x| ≤ _))
        · refine h3.trans ((integral_add i1 i2).trans_le ?_)
          rw [show θ ^ (n + 1) * G = θ ^ n * (θ * G) by ring]
          linarith
        · refine le_trans (le_of_eq (congrArg abs ?_)) (abs_add_le _ _)
          simp only [hAa f hf u hu, Pi.add_apply]
          ring
  have hlim : Tendsto (fun n : ℕ => V * (θ ^ n * G)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const G).const_mul V
  obtain ⟨n, hn⟩ := (hlim.eventually (ge_mem_nhds (half_pos hε))).exists
  obtain ⟨f, hf, hfb, hfi⟩ := key n G hG g hg hb (ε / 2) (half_pos hε)
  exact ⟨f, hf, hfb, by linarith⟩

end

section

variable {d : ℕ}

/-- `l - L` applied to `f`, cut off outside the box. -/
private def app_A (c : E d → E d) (α β : E d) (l : ℝ) (f : E d → ℝ) : E d → ℝ :=
  (box α β).indicator fun x => l * f x - LL c f x

section

variable {c : E d → E d} {p : ℝ → E d → Measure (E d)}
  {q : E d → E d → ℝ → E d → Measure (E d)}

private theorem app_A_cont (hc : ContDiffOn ℝ 1 c (orthant d)) {α β : E d} (hα : ∀ i, 0 < α i)
    (l : ℝ) {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContinuousOn (fun x => l * f x - LL c f x) (Icc α β) := by
  have hs : Icc α β ⊆ orthant d := fun x hx i => (hα i).trans_le (hx.1 i)
  refine (hf.continuous.const_mul l).continuousOn.sub (continuousOn_finsetSum _ fun i _ => ?_)
  exact ((app_pd_smooth (app_pd_smooth hf i) i).continuous.div_const 2).continuousOn.add
    (((continuousOn_pi.1 (hc.continuousOn.mono hs)) i).mul
      (app_pd_smooth hf i).continuous.continuousOn)

private theorem app_A_meas (hc : ContDiffOn ℝ 1 c (orthant d)) {α β : E d} (hα : ∀ i, 0 < α i)
    (l : ℝ) {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) : Measurable (app_A c α β l f) := by
  classical
  rw [app_A, ← piecewise_eq_indicator]
  exact ((app_A_cont hc hα l hf).mono (app_box_sub α β)).measurable_piecewise continuousOn_const
    (app_box_open α β).measurableSet

private theorem app_A_bdd (hc : ContDiffOn ℝ 1 c (orthant d)) {α β : E d} (hα : ∀ i, 0 < α i)
    (l : ℝ) {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) : ∃ M : ℝ, ∀ x, |app_A c α β l f x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (app_A_cont hc hα (β := β) l hf)
  refine ⟨max M 0, fun x => ?_⟩
  by_cases hx : x ∈ box α β
  · simpa [app_A, hx] using Or.inl (hM x (app_box_sub α β hx))
  · simp [app_A, hx]

private theorem app_tmeas (K : KD d c p q) (α β x : E d) {h : E d → ℝ} (hh : Measurable h) :
    Measurable fun t => ∫ y, h y ∂q α β t x := by
  let κ : ProbabilityTheory.Kernel ℝ (E d) :=
    ⟨fun t => q α β t x, (K.q_meas α β).comp (measurable_id.prodMk measurable_const)⟩
  exact (hh.stronglyMeasurable.integral_kernel (κ := κ)).measurable

private theorem app_ae_mem (K : KD d c p q) (α β : E d) (t : ℝ) (x : E d) :
    ∀ᵐ y ∂q α β t x, y ∈ box α β := K.q_supp α β t x

private theorem app_int_le (K : KD d c p q) {α β : E d} (hα : ∀ i, 0 < α i) {h : E d → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ y ∈ box α β, |h y| ≤ M) (t : ℝ) (x : E d) :
    |∫ y, h y ∂q α β t x| ≤ M := by
  have := app_fin K hα (β := β) t x
  refine (norm_integral_le_of_norm_le_const (f := h) (C := M)
    ((app_ae_mem K α β t x).mono hb)).trans (mul_le_of_le_one_right hM ?_)
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using app_mass K hα t x)

private theorem app_exp_int {l : ℝ} (hl : 0 < l) : IntegrableOn (fun t => Real.exp (-l * t))
    (Ioi 0) :=
  integrableOn_exp_mul_Ioi (by linarith) 0

/-- Resolvents are continuous for bounded convergence almost everywhere. -/
private theorem app_Rq_lim (K : KD d c p q) {α β : E d} (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i)
    {l : ℝ} (hl : 0 < l) {h : ℕ → E d → ℝ} {g : E d → ℝ} (hh : ∀ j, Measurable (h j)) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ j, ∀ y ∈ box α β, |h j y| ≤ M)
    (hlim : ∀ᵐ y ∂volume.restrict (box α β), Tendsto (fun j => h j y) atTop (𝓝 (g y))) (x : E d) :
    Tendsto (fun j => Rq (q α β) l (h j) x) atTop (𝓝 (Rq (q α β) l g x)) := by
  refine tendsto_integral_of_dominated_convergence (fun t => Real.exp (-l * t) * M)
    (fun j => ?_) ((app_exp_int hl).mul_const M) (fun j => .of_forall fun t => ?_)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => ?_)
  · exact ((by fun_prop : Measurable fun t => Real.exp (-l * t)).smul
      (app_tmeas K α β x (hh j))).aestronglyMeasurable
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (app_int_le K hα hM (hb j) t x) (Real.exp_pos _).le
  · have := app_fin K hα (β := β) t x
    have hac : q α β t x ≪ volume.restrict (box α β) := by
      rw [← app_restrict K α β t x]
      exact (Measure.AbsolutelyContinuous.mk fun N hN h0 =>
        app_null K hα hαβ hN h0 ht x).restrict _
    refine (tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun j => (hh j).aestronglyMeasurable) (integrable_const M)
      (fun j => (app_ae_mem K α β t x).mono (hb j)) (hac.ae_le hlim)).const_smul _

/-- The resolvent inverts `l - L` on sine functions. -/
private theorem app_Rq_A (K : KD d c p q) {α β : E d} (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i)
    {l : ℝ} (hl : 0 < l) {f : E d → ℝ} (hf : f ∈ SS α β) {x : E d} (hx : x ∈ box α β) :
    Rq (q α β) l (app_A c α β l f) x = f x := by
  have hsm := SS_contDiff hf
  have hm0 := app_A_meas K.c_smooth hα (β := β) 0 hsm
  obtain ⟨M, hM⟩ := app_A_bdd K.c_smooth hα (β := β) 0 hsm
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  set w : ℝ → ℝ := fun t => ∫ y, app_A c α β 0 f y ∂q α β t x with hw
  have hwm : Measurable w := app_tmeas K α β x hm0
  have hwb : ∀ t, |w t| ≤ M := fun t => app_int_le K hα hM0 (fun y _ => hM y) t x
  have hwL : ∀ t, ∫ y, LL c f y ∂q α β t x = -w t := fun t => by
    rw [hw, ← integral_neg]
    refine integral_congr_ae ((app_ae_mem K α β t x).mono fun y hy => ?_)
    simp [app_A, hy]
  have h1 : ∀ t, 0 < t → ∫ y, app_A c α β l f y ∂q α β t x =
      l * f x - l * (∫ r in Ioi (0 : ℝ), (Ici r).indicator (fun _ => w r) t) + w t := by
    intro t ht
    have := app_fin K hα (β := β) t x
    have e1 := q_fwd_eq K hα hαβ (hsm.contDiffOn.of_le (by simp))
      (fun y hy => SS_zero hαβ hf hy) x le_rfl ht.le
    rw [K.q_zero α β hα x hx, integral_dirac] at e1
    have e2 : ∫ y, app_A c α β l f y ∂q α β t x = l * (∫ y, f y ∂q α β t x) + w t := by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc α β)
        hsm.continuous.continuousOn
      rw [← integral_const_mul, hw, ← integral_add]
      · refine integral_congr_ae ((app_ae_mem K α β t x).mono fun y hy => ?_)
        simp [app_A, hy]
        ring
      · exact (Integrable.of_bound hsm.continuous.aestronglyMeasurable B
          ((app_ae_mem K α β t x).mono fun y hy => hB y (app_box_sub α β hy))).const_mul l
      · exact .of_bound hm0.aestronglyMeasurable M (.of_forall hM)
    have e3 : ∫ r in Ioi (0 : ℝ), (Ici r).indicator (fun _ => w r) t = ∫ r in (0 : ℝ)..t, w r := by
      have : (fun r => (Ici r).indicator (fun _ => w r) t) = (Iic t).indicator w := by
        funext r
        simp [indicator_apply]
      rw [this, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
        intervalIntegral.integral_of_le ht.le]
    rw [e2, e1, e3]
    simp only [hwL, intervalIntegral.integral_neg]
    ring
  have hE := app_exp_int hl
  set F : ℝ → ℝ → ℝ := fun t r => Real.exp (-l * t) * (Ici r).indicator (fun _ => w r) t with hF
  have hFi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hE2 := app_exp_int (half_pos hl)
    refine ((hE2.mul_prod hE2).const_mul M).mono' ?_ ?_
    · have h2 : Function.uncurry F = fun z : ℝ × ℝ =>
          Real.exp (-l * z.1) * {z : ℝ × ℝ | z.2 ≤ z.1}.indicator (fun z => w z.2) z := by
        funext z
        simp [hF, Function.uncurry, indicator_apply]
      rw [h2]
      exact ((by fun_prop : Measurable fun z : ℝ × ℝ => Real.exp (-l * z.1)).mul
        ((hwm.comp measurable_snd).indicator
          (measurableSet_le measurable_snd measurable_fst))).aestronglyMeasurable
    · refine .of_forall fun z => ?_
      simp only [Function.uncurry, hF, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      by_cases hz : z.2 ≤ z.1
      · rw [indicator_of_mem (mem_Ici.2 hz), ← Real.exp_add, mul_comm]
        refine mul_le_mul (hwb _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hM0
        nlinarith
      · rw [indicator_of_notMem (by simpa using hz)]
        simp only [norm_zero, mul_zero]
        positivity
  have h3 : ∫ t in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), F t r =
      l⁻¹ * ∫ r in Ioi (0 : ℝ), Real.exp (-l * r) * w r := by
    rw [integral_integral_swap hFi, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    have : (fun t => F t r) = (Ici r).indicator fun t => Real.exp (-l * t) * w r := by
      funext t
      by_cases h : t ∈ Ici r <;> simp [hF, h]
    simp only [this]
    rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.2 fun t ht => hr.trans_le ht,
      integral_Ici_eq_integral_Ioi, integral_mul_const, integral_exp_mul_Ioi (by linarith)]
    field_simp
  have i3 : IntegrableOn (fun t => ∫ r in Ioi (0 : ℝ), F t r) (Ioi 0) :=
    hFi.integral_prod_left
  have i4 : IntegrableOn (fun t => Real.exp (-l * t) * w t) (Ioi 0) :=
    hE.mul_bdd hwm.aestronglyMeasurable (.of_forall hwb)
  have h5 : Rq (q α β) l (app_A c α β l f) x = ∫ t in Ioi (0 : ℝ),
      (Real.exp (-l * t) * (l * f x) - l * (∫ r in Ioi (0 : ℝ), F t r) +
        Real.exp (-l * t) * w t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    simp only [smul_eq_mul, h1 t ht, hF, integral_const_mul]
    ring
  have i5 : IntegrableOn (fun t => Real.exp (-l * t) * (l * f x)) (Ioi 0) := hE.mul_const _
  have i6 : IntegrableOn (fun t => Real.exp (-l * t) * (l * f x) -
      l * ∫ r in Ioi (0 : ℝ), F t r) (Ioi 0) := i5.sub (i3.const_mul l)
  rw [h5, integral_add i6 i4, integral_sub i5 (i3.const_mul l), integral_const_mul, h3,
    integral_mul_const, integral_exp_mul_Ioi (by linarith)]
  simp only [mul_zero, Real.exp_zero]
  field_simp
  ring

end

end

section

variable {d : ℕ}

section KDsec

variable {c : E d → E d} {p : ℝ → E d → Measure (E d)}
  {q : E d → E d → ℝ → E d → Measure (E d)}

private theorem app_Rq_le (K : KD d c p q) {α β : E d} (hα : ∀ i, 0 < α i) {l : ℝ} (hl : 0 < l)
    {h : E d → ℝ} {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y ∈ box α β, |h y| ≤ M) (x : E d) :
    |Rq (q α β) l h x| ≤ M / l := by
  have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-l * t) * M = M / l := by
    rw [integral_mul_const, integral_exp_mul_Ioi (by linarith)]
    simp [div_eq_inv_mul]
  rw [← h1, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((app_exp_int hl).mul_const M) (.of_forall fun t => ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (app_int_le K hα hM hb t x) (Real.exp_pos _).le

/-- Bounded mean approximation gives a sequence with all the required limits. -/
private theorem app_lim (K : KD d c p q) {α β : E d} (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i)
    {l : ℝ} (hl : 0 < l) {g : E d → ℝ} (hg : Measurable g) {G M : ℝ}
    (hb : ∀ x ∈ box α β, |g x| ≤ G) (hM : 0 ≤ M)
    (H : ∀ ε, 0 < ε → ∃ f ∈ SS α β, (∀ x ∈ box α β, |app_A c α β l f x| ≤ M) ∧
      ∫ x in box α β, |app_A c α β l f x - g x| ≤ ε) :
    ∃ f : ℕ → E d → ℝ, (∀ j, f j ∈ SS α β) ∧
      (∀ j, ∀ x ∈ box α β, |app_A c α β l (f j) x| ≤ M ∧ |f j x| ≤ M / l) ∧
      (∀ᵐ x ∂volume.restrict (box α β),
        Tendsto (fun j => app_A c α β l (f j) x) atTop (𝓝 (g x))) ∧
      ∀ x ∈ box α β, Tendsto (fun j => f j x) atTop (𝓝 (Rq (q α β) l g x)) := by
  have hO := (app_box_open α β).measurableSet
  choose f hf hfM hfi using fun j : ℕ => H (1 / (j + 1)) (by positivity)
  have hm := fun j => app_A_meas K.c_smooth hα (β := β) l (SS_contDiff (hf j))
  have h1 : Tendsto (fun j => eLpNorm (app_A c α β l (f j) - g) 1 (volume.restrict (box α β)))
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun j => ?_
    have h3 : Integrable (app_A c α β l (f j) - g) (volume.restrict (box α β)) :=
      .sub (.of_bound (hm j).aestronglyMeasurable M (ae_restrict_of_forall_mem hO (hfM j)))
        (.of_bound hg.aestronglyMeasurable G (ae_restrict_of_forall_mem hO hb))
    rw [eLpNorm_one_eq_lintegral_eNorm h3.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm h3]
    exact ENNReal.ofReal_le_ofReal (hfi j)
  obtain ⟨ns, -, hns⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero h1).exists_seq_tendsto_ae
  refine ⟨fun j => f (ns j), fun j => hf _, fun j x hx => ⟨hfM _ x hx, ?_⟩, hns, fun x hx => ?_⟩
  · beta_reduce
    rw [← app_Rq_A K hα hαβ hl (hf (ns j)) hx]
    exact app_Rq_le K hα hl hM (hfM _) x
  · refine (app_Rq_lim K hα hαβ hl (fun j => hm (ns j)) hM (fun j => hfM _) hns x).congr
      fun j => app_Rq_A K hα hαβ hl (hf (ns j)) hx

private theorem app_A_add {α β : E d} (l : ℝ) :
    ∀ f ∈ SS α β, ∀ g ∈ SS α β, app_A c α β l (f + g) = app_A c α β l f + app_A c α β l g := by
  intro f hf g hg
  have h := app_LL_add c (SS_contDiff hf) (SS_contDiff hg) 1
  simp only [one_smul, one_mul] at h
  funext x
  by_cases hx : x ∈ box α β <;> simp [app_A, hx, h]
  ring

/-- Mean approximation for every positive spectral parameter. -/
private theorem app_H (K : KD d c p q) {α β : E d} (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i)
    {l : ℝ} (hl : 0 < l) : ∃ B : ℝ, 0 ≤ B ∧ ∀ G, 0 ≤ G → ∀ g, Measurable g →
      (∀ x ∈ box α β, |g x| ≤ G) → ∀ ε, 0 < ε → ∃ f ∈ SS α β,
        (∀ x ∈ box α β, |app_A c α β l f x| ≤ B * G) ∧
          ∫ x in box α β, |app_A c α β l f x - g x| ≤ ε := by
  have hO := (app_box_open α β).measurableSet
  have hAm : ∀ l', ∀ f ∈ SS α β, Measurable (app_A c α β l' f) := fun l' f hf =>
    app_A_meas K.c_smooth hα l' (SS_contDiff hf)
  obtain ⟨l₀, hl₀, hs⟩ := app_step1 K.c_smooth hα hαβ
  set L := max l₀ l with hLdef
  have hL : 0 < L := lt_max_of_lt_left hl₀
  have hlL : l ≤ L := le_max_right _ _
  have H1 := fun G hG g hg hb ε hε => app_iter (hAm L) (app_A_add L) (θ := 1 / 2) (C := 3 / 2)
    (by norm_num) (by norm_num) (by norm_num) (fun G hG g hg hb ε hε => by
      obtain ⟨φ, hφ, hφG, hφi⟩ := app_dense hαβ (m := volume.restrict (box α β)) hg hG hb hε
      rw [Measure.restrict_restrict hO, inter_self] at hφi
      obtain ⟨u, hu, hu1⟩ := hs L (le_max_left _ _) G hG φ hφ hφG
      have h1 : ∀ x ∈ box α β, |φ x - app_A c α β L u x| ≤ 1 / 2 * G := fun x hx => by
        simpa only [app_A, indicator_of_mem hx] using hu1 x hx
      refine ⟨u, hu, fun x => φ x - app_A c α β L u x,
        (SS_contDiff hφ).continuous.measurable.sub (hAm L u hu), h1, fun x hx => ?_, ?_⟩
      · have h2 := abs_le.1 (h1 x hx)
        have h3 := abs_le.1 (hφG x hx)
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · refine (integral_congr_ae (.of_forall fun x => ?_)).trans_le hφi
        exact congrArg abs (by ring)) (G := G) hG (g := g) hg hb (ε := ε) hε
  set θ := (L - l) / L with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hL.le
  have hθ1 : θ < 1 := (div_lt_one hL).2 (by linarith)
  refine ⟨6 / (1 - θ), div_nonneg (by norm_num) (by linarith), fun G hG g hg hb ε hε =>
    app_iter (hAm l) (app_A_add l) hθ0 hθ1 (by norm_num) (fun G hG g hg hb ε hε => ?_)
      hG hg hb hε⟩
  obtain ⟨f, hf, hfb, hfa, hfR⟩ := app_lim K hα hαβ hL hg hb
    (show 0 ≤ 3 / 2 / (1 - 1 / 2) * G by positivity) (H1 G hG g hg hb)
  have hb3 : 3 / 2 / (1 - 1 / 2) * G = 3 * G := by ring
  rw [hb3] at hfb
  set cl : ℝ → ℝ := fun s => max (-(G / L)) (min (G / L) s) with hcl
  have hGL : 0 ≤ G / L := by positivity
  have hclb : ∀ s, |cl s| ≤ G / L := fun s => abs_le.2 ⟨le_max_left _ _,
    max_le (by linarith) (min_le_left _ _)⟩
  have hclc : Continuous cl := by fun_prop
  have hAl : ∀ j, ∀ x ∈ box α β,
      app_A c α β l (f j) x = app_A c α β L (f j) x - (L - l) * f j x := fun j x hx => by
    simp only [app_A, indicator_of_mem hx]
    ring
  have hfm := fun j => (SS_contDiff (hf j)).continuous
  have hlim : Tendsto (fun j => ∫ x in box α β, |app_A c α β l (f j) x -
      (g x - (L - l) * cl (f j x))|) atTop (𝓝 (∫ _ in box α β, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => 3 * G + (L - l) * (3 * G / L) + (G + (L - l) * (G / L)))
      (fun j => ?_) (integrable_const _) (fun j => ae_restrict_of_forall_mem hO fun x hx => ?_) ?_
    · exact ((hAm l _ (hf j)).sub (hg.sub ((hclc.comp (hfm j)).measurable.const_mul
        (L - l)))).abs.aestronglyMeasurable
    · have hLl : 0 ≤ L - l := by linarith
      rw [Real.norm_eq_abs, abs_abs, hAl j x hx]
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hfb j x hx).1 ?_))
        ((abs_sub _ _).trans (add_le_add (hb x hx) ?_)))
      · rw [abs_mul, abs_of_nonneg hLl]
        exact mul_le_mul_of_nonneg_left (hfb j x hx).2 hLl
      · rw [abs_mul, abs_of_nonneg hLl]
        exact mul_le_mul_of_nonneg_left (hclb _) hLl
    · filter_upwards [hfa, ae_restrict_mem hO] with x hx hxb
      have h1 := hfR x hxb
      have h2 := abs_le.1 (app_Rq_le K hα hL hG hb x)
      have h3 : cl (Rq (q α β) L g x) = Rq (q α β) L g x := by
        simp only [hcl]
        rw [min_eq_right h2.2, max_eq_right h2.1]
      have h4 := ((hx.sub (h1.const_mul (L - l))).sub
        (((hclc.tendsto _).comp h1).const_mul (L - l) |>.const_sub (g x))).abs
      rw [h3, sub_self, abs_zero] at h4
      refine h4.congr fun j => ?_
      rw [hAl j x hxb]
      rfl
  rw [integral_zero] at hlim
  obtain ⟨j, hj⟩ := (hlim.eventually (ge_mem_nhds hε)).exists
  refine ⟨f j, hf j, fun x => (L - l) * cl (f j x),
    (hclc.comp (hfm j)).measurable.const_mul (L - l), fun x _ => ?_, fun x hx => ?_, hj⟩
  · have hLl : 0 ≤ L - l := by linarith
    rw [abs_mul, abs_of_nonneg hLl]
    refine (mul_le_mul_of_nonneg_left (hclb _) hLl).trans (le_of_eq ?_)
    rw [hθ]
    ring
  · have hLl : 0 ≤ L - l := by linarith
    have h1 : (L - l) * |f j x| ≤ 3 * G := by
      refine (mul_le_mul (sub_le_self L hl.le) (hfb j x hx).2 (abs_nonneg _) hL.le).trans
        (le_of_eq (mul_div_cancel₀ _ hL.ne'))
    rw [hAl j x hx]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hLl]
    linarith [(hfb j x hx).1]

/-- Bounded data are limits of generator images of sine functions. -/
private theorem approx (K : KD d c p q) {α β : E d} (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i)
    {l : ℝ} (hl : 0 < l) {g : E d → ℝ} (hg : Measurable g) {G : ℝ}
    (hb : ∀ x ∈ box α β, |g x| ≤ G) :
    ∃ f : ℕ → E d → ℝ, (∀ j, f j ∈ SS α β) ∧
      (∃ M : ℝ, ∀ j, ∀ x ∈ box α β, |l * f j x - LL c (f j) x| ≤ M ∧ |f j x| ≤ M) ∧
      (∀ᵐ x ∂volume.restrict (box α β),
        Tendsto (fun j => l * f j x - LL c (f j) x) atTop (𝓝 (g x))) ∧
      ∀ x ∈ box α β, Tendsto (fun j => f j x) atTop (𝓝 (Rq (q α β) l g x)) := by
  have hb' : ∀ x ∈ box α β, |g x| ≤ max G 0 := fun x hx => (hb x hx).trans (le_max_left _ _)
  obtain ⟨B, hB, H⟩ := app_H K hα hαβ hl
  obtain ⟨f, hf, hfb, hfa, hfR⟩ := app_lim K hα hαβ hl hg hb'
    (mul_nonneg hB (le_max_right G 0)) (H _ (le_max_right _ _) g hg hb')
  refine ⟨f, hf, ⟨max (B * max G 0) (B * max G 0 / l), fun j x hx => ?_⟩, ?_, hfR⟩
  · have h1 := (hfb j x hx).1
    simp only [app_A, indicator_of_mem hx] at h1
    exact ⟨h1.trans (le_max_left _ _), (hfb j x hx).2.trans (le_max_right _ _)⟩
  · filter_upwards [hfa, ae_restrict_mem (app_box_open α β).measurableSet] with x hx hxb
    simpa only [app_A, indicator_of_mem hxb] using hx

end KDsec

end

section

variable {d : ℕ}

/-- Schur triangularisation in a finite dimensional complex inner product space. -/
private theorem lin_schur (n : ℕ) : ∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V), Module.finrank ℂ V = n →
    ∃ b : OrthonormalBasis (Fin n) ℂ V, ∀ i j, j < i → inner ℂ (b i) (T (b j)) = 0 := by
  induction n with
  | zero =>
    intro V _ _ _ T h
    exact ⟨(stdOrthonormalBasis ℂ V).reindex (finCongr h), fun i => i.elim0⟩
  | succ n ih =>
    intro V _ _ _ T h
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv.2
    set u : V := ((‖v‖⁻¹ : ℝ) : ℂ) • v with hu
    have hu1 : ‖u‖ = 1 := by simp [hu, norm_smul, hv0]
    have hTu : T u = μ • u := by rw [hu, map_smul, hv.apply_eq_smul, smul_comm]
    have : Fact (Module.finrank ℂ V = n + 1) := ⟨h⟩
    have hu0 : u ≠ 0 := by rintro h0; simp [h0] at hu1
    set W : Submodule ℂ V := (ℂ ∙ u)ᗮ
    obtain ⟨b, hb⟩ := ih W (W.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ W.subtype)
      (Submodule.finrank_orthogonal_span_singleton hu0)
    have hub : ∀ i, inner ℂ u (b i : V) = 0 := fun i =>
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 (b i).2
    have ho : Orthonormal ℂ (Matrix.vecCons u fun i => (b i : V)) :=
      orthonormal_vecCons_iff.2 ⟨hu1, hub, b.orthonormal.comp_linearIsometry W.subtypeₗᵢ⟩
    refine ⟨OrthonormalBasis.mk ho
      (ho.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [h])).ge, ?_⟩
    intro i j hij
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hij)
    rw [OrthonormalBasis.coe_mk]
    induction j using Fin.cases with
    | zero => simp [hTu, inner_smul_right, inner_eq_zero_symm.1 (hub i)]
    | succ j => simpa using hb i j (by simpa using hij)

/-- The diagonal of a power of an upper triangular matrix. -/
private theorem lin_diag_pow {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.IsUpperTriangular)
    (k : ℕ)
    (i : Fin n) : (B ^ k) i i = B i i ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i, ih, pow_succ]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · rw [hB.pow k h, zero_mul]
      · rw [hB h, mul_zero]
    · simp

private theorem lin_frob {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    (A.conjTranspose * A).trace = ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [Finset.sum_comm]
  simp [Matrix.trace, Matrix.mul_apply, Complex.conj_mul']

/-- Eigenvalues with multiplicity, traces of powers and the inequality of Schur. -/
private theorem lin_schur_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    ∃ t : Fin (Fintype.card ι) → ℂ, A.charpoly.roots = Finset.univ.val.map t ∧
      (∀ k, (A ^ k).trace = ∑ i, t i ^ k) ∧
      ∀ k, ∑ i, ‖t i ^ k‖ ^ 2 ≤ ∑ i, ∑ j, ‖(A ^ k) i j‖ ^ 2 := by
  let e := EuclideanSpace.basisFun ι ℂ
  obtain ⟨b, hb⟩ := lin_schur (Fintype.card ι) (EuclideanSpace ℂ ι)
    ((LinearMap.toMatrixOrthonormal e).symm A) (by simp)
  let Φ := (LinearMap.toMatrixOrthonormal e).symm.trans (LinearMap.toMatrixOrthonormal b)
  have hB : (Φ A).IsUpperTriangular := fun i j hij => by
    simpa [Φ, LinearMap.toMatrixOrthonormal_apply_apply] using hb i j hij
  have hΦ : ∀ X, ∃ T, X = LinearMap.toMatrix e.toBasis e.toBasis T ∧
      Φ X = LinearMap.toMatrix b.toBasis b.toBasis T := fun X =>
    ⟨_, ((LinearMap.toMatrixOrthonormal e).apply_symm_apply X).symm, rfl⟩
  have htr : ∀ X, (Φ X).trace = X.trace := fun X => by
    obtain ⟨T, h, h'⟩ := hΦ X
    rw [h', h, ← LinearMap.trace_eq_matrix_trace, ← LinearMap.trace_eq_matrix_trace]
  have hch : (Φ A).charpoly = A.charpoly := by
    obtain ⟨T, h, h'⟩ := hΦ A
    rw [h', h, LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]
  refine ⟨fun i => Φ A i i, ?_, fun k => ?_, fun k => ?_⟩
  · rw [← hch, Matrix.charpoly_of_isUpperTriangular _ hB]
    refine (congrArg Polynomial.roots ?_).trans
      (Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map fun i => Φ A i i))
    rw [Multiset.map_map]
    rfl
  · rw [← htr, map_pow]
    exact Finset.sum_congr rfl fun i _ => lin_diag_pow hB k i
  · have h1 : ∑ i, ∑ j, ‖(A ^ k) i j‖ ^ 2 = ∑ i, ∑ j, ‖(Φ A ^ k) i j‖ ^ 2 := by
      have := htr ((A ^ k).conjTranspose * A ^ k)
      rw [map_mul, ← Matrix.star_eq_conjTranspose, map_star, Matrix.star_eq_conjTranspose,
        Matrix.star_eq_conjTranspose, lin_frob, lin_frob, map_pow] at this
      exact_mod_cast this.symm
    rw [h1]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← lin_diag_pow hB k i]
    exact Finset.single_le_sum (f := fun j => ‖(Φ A ^ k) i j‖ ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i)

/-- Trace bound from one large eigenvalue and a Hilbert-Schmidt bound. -/
private theorem trace_upper {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) {k : ℕ}
    (hk : 0 < k) {B R δ : ℝ} (hB : ∑ i, ∑ j, ((M ^ k) i j) ^ 2 ≤ B) (hδ : 0 < δ)
    (h1 : ((eigs M).filter fun κ => δ < ‖κ‖).card ≤ 1) (hR0 : 0 ≤ R)
    (hR : ∀ κ ∈ eigs M, ‖κ‖ ≤ R) :
    (M ^ (3 * k)).trace ≤ R ^ (3 * k) + δ ^ k * B := by
  have _ := hk
  obtain ⟨t, ht, htr, hS⟩ := lin_schur_sum (M.map (algebraMap ℝ ℂ))
  change eigs M = _ at ht
  have hpow : ∀ n, M.map (algebraMap ℝ ℂ) ^ n = (M ^ n).map (algebraMap ℝ ℂ) := fun n =>
    (map_pow (algebraMap ℝ ℂ).mapMatrix M n).symm
  have hB' : ∑ i, ‖t i ^ k‖ ^ 2 ≤ B := by
    refine (hS k).trans (le_trans (le_of_eq ?_) hB)
    rw [hpow]
    simp
  have hT : (M ^ (3 * k)).trace ≤ ∑ i, ‖t i‖ ^ (3 * k) := by
    have h := htr (3 * k)
    rw [hpow, ← AddMonoidHom.map_trace (algebraMap ℝ ℂ)] at h
    calc (M ^ (3 * k)).trace ≤ ‖((M ^ (3 * k)).trace : ℂ)‖ := by
          rw [Complex.norm_real]; exact le_abs_self _
      _ ≤ _ := by
          refine (congrArg norm h).le.trans ((norm_sum_le _ _).trans ?_)
          simp
  have hsub : ((Finset.univ.filter fun i => δ < ‖t i‖)).card ≤ 1 := by
    rw [ht, Multiset.filter_map, Multiset.card_map] at h1
    exact h1
  have hR' : ∀ i, ‖t i‖ ≤ R := fun i => hR _ (by simp [ht])
  refine hT.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun i => δ < ‖t i‖]
  gcongr ?_ + ?_
  · refine (Finset.sum_le_card_nsmul _ _ (R ^ (3 * k)) fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hR' i) _).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hsub)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hB' (by positivity))
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i hi => ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun i => by positivity)
    have h3 : ‖t i‖ ^ (3 * k) = ‖t i‖ ^ k * ‖t i ^ k‖ ^ 2 := by rw [norm_pow]; ring
    rw [h3]
    gcongr
    simpa using hi

end

section

variable {d : ℕ}

section linHS

open scoped Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem lin_norm_sq (A : Matrix ι ι ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp

/-- The Frobenius norm is controlled by the rank and the operator norm. -/
private theorem lin_rank_op (A : Matrix ι ι ℝ) {c : ℝ}
    (hA : ∀ g : ι → ℝ, ∑ i, A.mulVec g i ^ 2 ≤ c * ∑ i, g i ^ 2) : ‖A‖ ^ 2 ≤ A.rank * c := by
  have H := Matrix.isHermitian_conjTranspose_mul_self A
  have h1 : ‖A‖ ^ 2 = ∑ i, H.eigenvalues i := by
    have h := H.trace_eq_sum_eigenvalues
    rw [lin_norm_sq, Finset.sum_comm]
    simpa [Matrix.trace, Matrix.mul_apply, pow_two] using h
  have h2 : ∀ i, H.eigenvalues i ≤ c := fun i => by
    have h := hA (H.eigenvectorBasis i)
    have h3 : ∑ j, H.eigenvectorBasis i j ^ 2 = 1 := by
      have h := EuclideanSpace.real_norm_sq_eq (H.eigenvectorBasis i)
      rwa [H.eigenvectorBasis.orthonormal.1 i, one_pow, eq_comm] at h
    rw [h3, mul_one] at h
    refine le_trans (le_of_eq ?_) h
    rw [H.eigenvalues_eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_conjTranspose]
    simp [dotProduct, pow_two]
  rw [h1, ← Matrix.rank_conjTranspose_mul_self A, H.rank_eq_card_non_zero_eigs,
    Fintype.card_subtype, ← nsmul_eq_mul, ← Finset.sum_filter_ne_zero]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ => h2 i

private theorem lin_op_pow {A : Matrix ι ι ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ g : ι → ℝ, ∑ i, A.mulVec g i ^ 2 ≤ c * ∑ i, g i ^ 2) (n : ℕ) (g : ι → ℝ) :
    ∑ i, (A ^ n).mulVec g i ^ 2 ≤ c ^ n * ∑ i, g i ^ 2 := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, pow_succ, mul_assoc]
    exact (ih _).trans (mul_le_mul_of_nonneg_left (hA g) (by positivity))

omit [DecidableEq ι] in
private theorem lin_rank_add (A B : Matrix ι ι ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private theorem lin_rank_pow (A B : Matrix ι ι ℝ) (n : ℕ) :
    (A ^ n - B ^ n).rank ≤ n * (A - B).rank := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : A ^ (n + 1) - B ^ (n + 1) = (A ^ n - B ^ n) * B + A ^ n * (A - B) := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [h, add_one_mul]
    exact (lin_rank_add _ _).trans (add_le_add ((Matrix.rank_mul_le_left _ _).trans ih)
      (Matrix.rank_mul_le_right _ _))

/-- Frobenius bound for a difference of low rank. -/
private theorem lin_diff {X Y : Matrix ι ι ℝ} {r c K : ℝ} (hr : ((X - Y).rank : ℝ) ≤ r) (hc : 0 ≤ c)
    (hX : ∀ g : ι → ℝ, ∑ i, X.mulVec g i ^ 2 ≤ c * ∑ i, g i ^ 2)
    (hY : ∀ g : ι → ℝ, ∑ i, Y.mulVec g i ^ 2 ≤ c * ∑ i, g i ^ 2) (hK : 0 ≤ K)
    (h : r * (4 * c) ≤ K ^ 2) : ‖X - Y‖ ≤ K := by
  refine abs_le_of_sq_le_sq' ?_ hK |>.2
  refine (lin_rank_op (c := 4 * c) _ fun g => ?_).trans
    ((mul_le_mul_of_nonneg_right hr (by positivity)).trans h)
  have h1 : ∑ i, (X - Y).mulVec g i ^ 2 ≤ ∑ i, (2 * X.mulVec g i ^ 2 + 2 * Y.mulVec g i ^ 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Matrix.sub_mulVec, Pi.sub_apply]
    nlinarith [sq_nonneg (X.mulVec g i + Y.mulVec g i)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  linarith [hX g, hY g]

end linHS

open scoped Matrix.Norms.Frobenius in
/-- From approximation numbers to a Hilbert-Schmidt bound for a power. -/
private theorem hs_of_approx (a : ℕ) (C : ℝ) : ∃ B : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (F : ℕ → Matrix ι ι ℝ) (m : ℕ),
    (∀ j ≤ m, (F j).rank ≤ 2 ^ (a * j)) → F m = 1 →
    (∀ j ≤ m, ∀ g : ι → ℝ, ∑ i, ((g - (F j).mulVec g) i) ^ 2 ≤ ∑ i, g i ^ 2) →
    (∀ j ≤ m, ∀ g : ι → ℝ, ∑ i, ((M.mulVec g - (F j).mulVec (M.mulVec g)) i) ^ 2 ≤
      (C * (1 / 2) ^ j) ^ 2 * ∑ i, g i ^ 2) →
    (∀ g : ι → ℝ, ∑ i, (M.mulVec g i) ^ 2 ≤ C ^ 2 * ∑ i, g i ^ 2) →
    ∑ i, ∑ j, ((M ^ (a + 1)) i j) ^ 2 ≤ B := by
  set k := a + 1 with hk
  set K : ℝ := √(8 * k * 2 ^ a * (C ^ 2) ^ k) with hKdef
  have hK : K ^ 2 = 8 * k * 2 ^ a * (C ^ 2) ^ k := Real.sq_sqrt (by positivity)
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  refine ⟨(3 * K) ^ 2, fun ι _ _ M F m hF hm _ hA hM => ?_⟩
  set A : ℕ → Matrix ι ι ℝ := fun j => M - F j * M with hAdef
  have hAm : A m = 0 := by simp [hAdef, hm]
  have hop : ∀ j ≤ m, ∀ g : ι → ℝ, ∑ i, (A j).mulVec g i ^ 2 ≤
      (C * (1 / 2) ^ j) ^ 2 * ∑ i, g i ^ 2 := fun j hj g => by
    simpa [hAdef, Matrix.sub_mulVec, Matrix.mulVec_mulVec] using hA j hj g
  have hrk : ∀ j ≤ m, ((M ^ k - A j ^ k).rank : ℝ) ≤ k * 2 ^ (a * j) := fun j hj => by
    refine le_trans (Nat.cast_le.2 (lin_rank_pow M (A j) k)) ?_
    rw [Nat.cast_mul]
    gcongr
    have h : (M - A j).rank ≤ 2 ^ (a * j) := by
      simpa [hAdef] using (Matrix.rank_mul_le_left (F j) M).trans (hF j hj)
    exact_mod_cast h
  have h0 : ‖M ^ k - A 0 ^ k‖ ≤ K := by
    refine lin_diff (hrk 0 m.zero_le) (c := (C ^ 2) ^ k) (by positivity)
      (lin_op_pow (sq_nonneg C) hM k) (lin_op_pow (sq_nonneg C) (by simpa using hop 0 m.zero_le) k)
      hK0 ?_
    rw [hK]
    have : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
    have h3 : (0 : ℝ) ≤ k * (C ^ 2) ^ k := by positivity
    simp only [mul_zero, pow_zero]
    nlinarith
  have h1 : ∀ j < m, ‖A j ^ k - A (j + 1) ^ k‖ ≤ K * (1 / 2) ^ j := fun j hj => by
    refine lin_diff (r := 2 * k * 2 ^ (a * (j + 1))) (c := ((C * (1 / 2) ^ j) ^ 2) ^ k) ?_
      (by positivity) (lin_op_pow (sq_nonneg _) (hop j hj.le) k)
      (lin_op_pow (sq_nonneg _) (fun g => (hop (j + 1) hj g).trans ?_) k) (by positivity) ?_
    · have h : A j ^ k - A (j + 1) ^ k = (M ^ k - A (j + 1) ^ k) + -1 * (M ^ k - A j ^ k) := by
        noncomm_ring
      have h2 := (lin_rank_add (M ^ k - A (j + 1) ^ k) (-1 * (M ^ k - A j ^ k))).trans
        (Nat.add_le_add_left (Matrix.rank_mul_le_right _ _) _)
      rw [← h] at h2
      have h3 : (2 : ℝ) ^ (a * j) ≤ 2 ^ (a * (j + 1)) :=
        pow_le_pow_right₀ (by norm_num) (by gcongr; omega)
      have h4 : (k : ℝ) * 2 ^ (a * j) ≤ k * 2 ^ (a * (j + 1)) := by gcongr
      have h5 : ((A j ^ k - A (j + 1) ^ k).rank : ℝ) ≤
        (M ^ k - A (j + 1) ^ k).rank + (M ^ k - A j ^ k).rank := by exact_mod_cast h2
      linarith [hrk j hj.le, hrk (j + 1) hj]
    · gcongr ?_ * _
      rw [mul_pow, mul_pow]
      gcongr 2
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    · rw [mul_pow K, hK]
      have h6 : (2 : ℝ) ^ (a * (j + 1)) * (((1 / 2) ^ j) ^ 2) ^ k =
          2 ^ a * ((1 / 2) ^ j) ^ 2 * (1 / 2) ^ (a * j) := by
        have h : ((2 : ℝ) ^ j) ^ a * ((1 / 2) ^ j) ^ a = 1 := by
          rw [← mul_pow, ← mul_pow]; norm_num
        rw [hk, mul_add_one, pow_add, mul_comm a j, pow_mul, pow_mul]
        linear_combination (2 ^ a * ((1 / 2 : ℝ) ^ j) ^ 2 * ((1 / 2) ^ j) ^ a) * h
      have h7 : ((1 : ℝ) / 2) ^ (a * j) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc _ = 8 * k * (C ^ 2) ^ k * (2 ^ (a * (j + 1)) * (((1 / 2) ^ j) ^ 2) ^ k) := by ring
        _ = 8 * k * 2 ^ a * (C ^ 2) ^ k * ((1 / 2) ^ j) ^ 2 * (1 / 2) ^ (a * j) := by
          rw [h6]; ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) h7
  have h2 : ‖A 0 ^ k - A m ^ k‖ ≤ 2 * K := by
    rw [← Finset.sum_range_sub' (fun j => A j ^ k)]
    refine (norm_sum_le_of_le _ fun j hj => h1 j (Finset.mem_range.1 hj)).trans ?_
    rw [← Finset.mul_sum, mul_comm]
    gcongr
    exact sum_geometric_two_le m
  rw [← lin_norm_sq]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h3 : M ^ k = (M ^ k - A 0 ^ k) + (A 0 ^ k - A m ^ k) := by simp [hAm, hk]
  rw [h3]
  linarith [norm_add_le (M ^ k - A 0 ^ k) (A 0 ^ k - A m ^ k)]

end

section

/-! The Hilbert-Schmidt bound. -/

variable {d : ℕ} {α β : E d}

/-- Square integral of a step function. -/
private theorem hsb_step {m : ℕ} (g : (Fin d → Fin (4 ^ m)) → ℝ) :
    ∫ x in box α β, (∑ J, g J * (cube m J).indicator (fun _ => (1 : ℝ)) x) ^ 2 ≤
      (((2 : ℝ) ^ m) ^ d)⁻¹ * ∑ J, g J ^ 2 := by
  have hm : ∀ J : Fin d → Fin (4 ^ m), MeasurableSet (cube m J) := fun J => by
    rw [hsb_cube]
    exact hsb_q_meas _ _
  have hv : ∀ J : Fin d → Fin (4 ^ m), volume (cube m J) =
      ENNReal.ofReal ((((2 : ℝ) ^ m) ^ d)⁻¹) := fun J => by rw [hsb_cube, hsb_q_vol]
  have h1 : ∀ x : E d, (∑ J, g J * (cube m J).indicator (fun _ => (1 : ℝ)) x) ^ 2 =
      ∑ J, g J ^ 2 * (cube m J).indicator (fun _ => (1 : ℝ)) x := fun x => by
    by_cases hx : ∃ J, x ∈ cube m J
    · obtain ⟨J, hJ⟩ := hx
      have h2 : ∀ J', J' ≠ J → x ∉ cube m J' := fun J' h h' => by
        rw [hsb_cube] at hJ h'
        exact Set.disjoint_left.1 (hsb_q_disj (hsb_c_inj.ne h)) h' hJ
      rw [Finset.sum_eq_single J (fun J' _ h => by simp [h2 J' h]) (by simp),
        Finset.sum_eq_single J (fun J' _ h => by simp [h2 J' h]) (by simp)]
      simp [hJ]
    · simp only [not_exists] at hx
      simp [hx]
  have h3 : ∀ J : Fin d → Fin (4 ^ m), Integrable
      ((cube m J).indicator fun _ => (1 : ℝ)) := fun J =>
    (integrable_indicator_iff (hm J)).2 (integrableOn_const (by rw [hv]; simp))
  have h4 : Integrable fun x : E d =>
      ∑ J, g J ^ 2 * (cube m J).indicator (fun _ => (1 : ℝ)) x :=
    integrable_finsetSum _ fun J _ => (h3 J).const_mul _
  simp only [h1]
  refine (setIntegral_le_integral h4 (Eventually.of_forall fun x =>
    Finset.sum_nonneg fun J _ => mul_nonneg (sq_nonneg _)
      (indicator_nonneg (fun _ _ => zero_le_one) _))).trans (le_of_eq ?_)
  rw [integral_finsetSum _ fun J _ => (h3 J).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [integral_const_mul, integral_indicator (hm J), setIntegral_const, Measure.real, hv,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one, mul_comm]

/-- Approximation of the discretised resolvent of a box. -/
private theorem hsb_lim {c : E d → E d} {p : ℝ → E d → Measure (E d)}
    {q : E d → E d → ℝ → E d → Measure (E d)} (K : KD d c p q) {Θ : E d → ℝ} {c0 C0 : ℝ}
    (hW : Coer c Θ c0 C0) {l : ℝ} (hl : C0 + 1 ≤ l) (hl0 : 0 < l) {n : ℕ}
    (hα : ∀ i, 0 < lo d n i) (hαβ : ∀ i, lo d n i < hi d n i) (m : ℕ)
    (g : (Fin d → Fin (4 ^ m)) → ℝ) :
    (∀ j ≤ m, ∑ I, (((Mat q Θ l n m).mulVec g -
        (hsb_F d m j).mulVec ((Mat q Θ l n m).mulVec g)) I) ^ 2 ≤
      ((1 / 2) ^ j) ^ 2 * ((2 ^ (d + 1) * d + 1 / (2 * c0)) * ∑ I, g I ^ 2)) ∧
    ∑ I, (Mat q Θ l n m).mulVec g I ^ 2 ≤ ∑ I, g I ^ 2 := by
  classical
  set D := box (lo d n) (hi d n)
  have hO : MeasurableSet D := (hsb_open_box _ _).measurableSet
  have hm : ∀ J : Fin d → Fin (4 ^ m), MeasurableSet (cube m J) := fun J => by
    rw [hsb_cube]
    exact hsb_q_meas _ _
  have hDc : IsCompact (closure D) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hsb_closure_box
  have hDo : closure D ⊆ orthant d := hsb_closure_orthant hα
  have hΘc := hW.1.continuousOn
  have hDf : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt hDc.measure_lt_top⟩
  obtain ⟨E1, hE1⟩ := hDc.exists_bound_of_continuousOn (hΘc.mono hDo).rexp
  obtain ⟨E2, hE2⟩ := hDc.exists_bound_of_continuousOn (hΘc.mono hDo).neg.rexp
  have hg : ∀ J : Fin d → Fin (4 ^ m),
      Measurable ((cube m J ∩ D).indicator fun y => Real.exp (Θ y)) := fun J => by
    have h1 : cube m J ∩ D ⊆ orthant d := fun x hx => hDo (subset_closure hx.2)
    rw [← Set.piecewise_eq_indicator]
    exact ((hΘc.mono h1).rexp).measurable_piecewise
      continuousOn_const ((hm J).inter hO)
  have hgb : ∀ J : Fin d → Fin (4 ^ m), ∀ x ∈ D,
      |(cube m J ∩ D).indicator (fun y => Real.exp (Θ y)) x| ≤ E1 := fun J x hx => by
    have := hE1 x (subset_closure hx)
    by_cases h : x ∈ cube m J ∩ D
    · rwa [indicator_of_mem h]
    · rw [indicator_of_notMem h, abs_zero]
      exact (norm_nonneg _).trans this
  choose f hf hfM hfg hfR using fun J => approx K hα hαβ hl0 (hg J) (hgb J)
  choose M hM using hfM
  have hfs : ∀ J a, ContDiff ℝ ∞ (f J a) := fun J a => SS_contDiff (hf J a)
  set F : ℕ → E d → ℝ := fun a x => ∑ J, g J * f J a x with hF
  have hFS : ∀ a, F a ∈ SS (lo d n) (hi d n) := fun a => by
    have : F a = ∑ J, g J • f J a := by
      ext x
      simp [hF, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun J _ => Submodule.smul_mem _ _ (hf J a)
  set u : ℕ → (Fin d → Fin (4 ^ m)) → ℝ := fun a I =>
    ((2 : ℝ) ^ m) ^ d * ∫ x in cube m I ∩ D, Real.exp (-Θ x) * F a x with hu
  have hub := fun a => hsb_main K.c_smooth hW hα hαβ (hFS a) hl (u := u a) fun _ => rfl
  have hu_lim : Tendsto u atTop (𝓝 ((Mat q Θ l n m).mulVec g)) := by
    refine tendsto_pi_nhds.2 fun I => ?_
    have h1 : ∀ a, u a I = ∑ J, (((2 : ℝ) ^ m) ^ d *
        ∫ x in cube m I ∩ D, Real.exp (-Θ x) * f J a x) * g J := fun a => by
      have hi : ∀ J, IntegrableOn (fun x => Real.exp (-Θ x) * f J a x) (cube m I ∩ D) :=
        fun J => (hsb_on_box hα (hΘc.neg.rexp.mul (hfs J a).continuous.continuousOn)).mono_set
          inter_subset_right
      have h2 : ∀ x, Real.exp (-Θ x) * F a x =
          ∑ J, g J * (Real.exp (-Θ x) * f J a x) := fun x => by
        rw [hF, Finset.mul_sum]
        exact Finset.sum_congr rfl fun J _ => by ring
      simp only [hu, h2]
      rw [integral_finsetSum _ fun J _ => (hi J).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [integral_const_mul]
      ring
    simp only [h1, Matrix.mulVec, dotProduct, Mat]
    refine tendsto_finsetSum _ fun J _ => Tendsto.mul_const _ (Tendsto.const_mul _ ?_)
    refine tendsto_integral_of_dominated_convergence (fun _ => E2 * M J) (fun a => ?_) ?_
      (fun a => ?_) ?_
    · exact ((hsb_on_box hα (hΘc.neg.rexp.mul
        (hfs J a).continuous.continuousOn)).mono_set inter_subset_right).aestronglyMeasurable
    · exact (integrable_const (μ := volume.restrict D) _).mono_measure
        (Measure.restrict_mono inter_subset_right le_rfl)
    · refine (ae_restrict_iff' ((hm I).inter hO)).2 (Eventually.of_forall fun x hx => ?_)
      rw [norm_mul]
      have h2 := hE2 x (subset_closure hx.2)
      exact mul_le_mul h2 (hM J a x hx.2).2 (norm_nonneg _) ((norm_nonneg _).trans h2)
    · refine (ae_restrict_iff' ((hm I).inter hO)).2 (Eventually.of_forall fun x hx => ?_)
      exact (hfR J x hx.2).const_mul _
  set R : ℕ → ℝ := fun a =>
    ∫ x in D, (Real.exp (-Θ x) * (l * F a x - LL c (F a) x)) ^ 2 with hR
  have hR_lim : Tendsto R atTop (𝓝 (∫ x in D,
      (∑ J, g J * (cube m J).indicator (fun _ => (1 : ℝ)) x) ^ 2)) := by
    have h1 : ∀ a x, Real.exp (-Θ x) * (l * F a x - LL c (F a) x) =
        ∑ J, g J * (Real.exp (-Θ x) * (l * f J a x - LL c (f J a) x)) := fun a x => by
      rw [hF, hsb_LL_sum fun J => hfs J a, Finset.mul_sum, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun J _ => by ring
    refine tendsto_integral_of_dominated_convergence (fun _ => (∑ J, |g J| * (E2 * M J)) ^ 2)
      (fun a => ?_) (integrable_const _) (fun a => ?_) ?_
    · have hs := SS_contDiff (hFS a)
      exact (hsb_on_box hα ((hΘc.neg.rexp.mul ((hs.continuous.const_mul l).continuousOn.sub
        (hsb_LL_cont K.c_smooth.continuousOn hs))).pow 2)).aestronglyMeasurable
    · refine (ae_restrict_iff' hO).2 (Eventually.of_forall fun x hx => ?_)
      rw [norm_pow, h1]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun J _ => ?_)) 2
      rw [norm_mul, norm_mul]
      have h2 := hE2 x (subset_closure hx)
      exact mul_le_mul_of_nonneg_left (mul_le_mul h2 (hM J a x hx).1 (norm_nonneg _)
        ((norm_nonneg _).trans h2)) (norm_nonneg _)
    · filter_upwards [ae_all_iff.2 hfg, ae_restrict_mem hO] with x hx hxD
      simp only [h1]
      refine (tendsto_finsetSum _ fun J _ => ?_).pow 2
      have h2 : (cube m J).indicator (fun _ => (1 : ℝ)) x = Real.exp (-Θ x) *
          (cube m J ∩ D).indicator (fun y => Real.exp (Θ y)) x := by
        by_cases h : x ∈ cube m J
        · rw [indicator_of_mem h, indicator_of_mem (show x ∈ cube m J ∩ D from ⟨h, hxD⟩),
            ← Real.exp_add, neg_add_cancel, Real.exp_zero]
        · rw [indicator_of_notMem h,
            indicator_of_notMem fun h' : x ∈ cube m J ∩ D => h h'.1, mul_zero]
      rw [h2]
      exact ((hx J).const_mul _).const_mul _
  have hN : (0 : ℝ) < ((2 : ℝ) ^ m) ^ d := by positivity
  have hst : ((2 : ℝ) ^ m) ^ d * (∫ x in D,
      (∑ J, g J * (cube m J).indicator (fun _ => (1 : ℝ)) x) ^ 2) ≤ ∑ J, g J ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (hsb_step g) hN.le).trans (le_of_eq ?_)
    rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
  have hc0 := hW.2.1
  constructor
  · intro j hj
    have hcont : Continuous fun v : (Fin d → Fin (4 ^ m)) → ℝ =>
        ∑ I, ((v - (hsb_F d m j).mulVec v) I) ^ 2 := by
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
      fun_prop
    have h1 := le_of_tendsto_of_tendsto' ((hcont.tendsto _).comp hu_lim)
      ((hR_lim.const_mul (2 ^ (d + 1) * d + 1 / (2 * c0))).const_mul
        (((2 : ℝ) ^ m) ^ d * ((1 / 2) ^ j) ^ 2)) fun a => (hub a).1 j hj
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left hst (show (0 : ℝ) ≤ ((1 / 2) ^ j) ^ 2 *
      (2 ^ (d + 1) * d + 1 / (2 * c0)) by positivity)
    linarith
  · have hcont : Continuous fun v : (Fin d → Fin (4 ^ m)) → ℝ => ∑ I, v I ^ 2 := by fun_prop
    exact (le_of_tendsto_of_tendsto' ((hcont.tendsto _).comp hu_lim)
      (hR_lim.const_mul (((2 : ℝ) ^ m) ^ d)) fun a => (hub a).2).trans hst

/-- Hilbert-Schmidt bound for a power of the discretised resolvent, uniform in the box and in
the mesh. The exponent depends on the dimension only. -/
private theorem hs_bound (d : ℕ) : ∃ k : ℕ, 0 < k ∧ ∀ (c : E d → E d) (p : ℝ → E d → Measure (E d))
    (q : E d → E d → ℝ → E d → Measure (E d)), KD d c p q → ∀ (Θ : E d → ℝ) (c0 C0 : ℝ),
    Coer c Θ c0 C0 → ∀ l : ℝ, C0 + 1 ≤ l → 0 < l → ∃ B : ℝ, ∀ n m : ℕ,
      ∑ I, ∑ J, ((Mat q Θ l n m ^ k) I J) ^ 2 ≤ B := by
  refine ⟨3 * d + 1, Nat.succ_pos _, fun c p q K Θ c0 C0 hW l hl hl0 => ?_⟩
  have hc0 := hW.2.1
  set A : ℝ := 2 ^ (d + 1) * d + 1 / (2 * c0)
  have hA : 0 ≤ A := by positivity
  obtain ⟨B, hB⟩ := hs_of_approx (3 * d) (A + 1)
  refine ⟨B, fun n m => ?_⟩
  have hα : ∀ i, 0 < lo d n i := fun i => by
    simp only [lo]
    positivity
  have key : ∀ g : (Fin d → Fin (4 ^ m)) → ℝ,
      (∀ j ≤ m, ∑ I, (((Mat q Θ l n m).mulVec g -
        (hsb_F d m j).mulVec ((Mat q Θ l n m).mulVec g)) I) ^ 2 ≤
        ((1 / 2) ^ j) ^ 2 * (A * ∑ I, g I ^ 2)) ∧
      ∑ I, (Mat q Θ l n m).mulVec g I ^ 2 ≤ ∑ I, g I ^ 2 := fun g => by
    by_cases hαβ : ∀ i, lo d n i < hi d n i
    · exact hsb_lim K hW hl hl0 hα hαβ m g
    · obtain ⟨i, hle⟩ := not_forall.1 hαβ
      have hbox : box (lo d n) (hi d n) = ∅ :=
        Set.univ_pi_eq_empty (i := i) (Ioo_eq_empty hle)
      have hM : Mat q Θ l n m = 0 := by
        ext I J
        simp [Mat, hbox]
      have hg : 0 ≤ ∑ I, g I ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine ⟨fun j _ => ?_, by simpa [hM] using hg⟩
      simp only [hM, Matrix.zero_mulVec, Matrix.mulVec_zero, sub_zero, Pi.zero_apply]
      simpa using by positivity
  refine hB _ (Mat q Θ l n m) (hsb_F d m) m (fun j _ => hsb_rank d m j) (hsb_F_top d m)
    (fun j hj g => hsb_contr hj g) (fun j hj g => ((key g).1 j hj).trans ?_)
    fun g => (key g).2.trans ?_
  · have hg : 0 ≤ ∑ I, g I ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [mul_pow, mul_comm ((A + 1) ^ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by nlinarith) hg)
      (by positivity)
  · exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by nlinarith)

end

section

/-! Resolvents of measurable families of sub-probability measures, and `res_eig`. -/

open scoped ENNReal NNReal BigOperators BoundedContinuousFunction ContDiff ProbabilityTheory

/-- A jointly measurable family of measures of mass at most one. -/
private structure few_K {S : Type*} [MeasurableSpace S] (Q : ℝ → S → Measure S) : Prop where
  meas : Measurable fun z : ℝ × S => Q z.1 z.2
  mass : ∀ t x, Q t x univ ≤ 1

variable {S F : Type*} [MeasurableSpace S] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Q P : ℝ → S → Measure S}

private theorem few_fin (h : few_K Q) (t : ℝ) (x : S) : IsFiniteMeasure (Q t x) :=
  ⟨(h.mass t x).trans_lt ENNReal.one_lt_top⟩

omit [NormedSpace ℝ F] in
private theorem few_int (h : few_K Q) {g : S → F} (hg : StronglyMeasurable g) {M : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) (t : ℝ) (x : S) : Integrable g (Q t x) := by
  have := few_fin h t x
  exact Integrable.of_bound hg.aestronglyMeasurable M (ae_of_all _ hM)

private theorem few_bd (h : few_K Q) {g : S → F} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, ‖g x‖ ≤ M) (t : ℝ) (x : S) : ‖∫ y, g y ∂Q t x‖ ≤ M := by
  have := few_fin h t x
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ hM)).trans ?_
  have : (Q t x).real univ ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h.mass t x)
  nlinarith

private theorem few_sm (h : few_K Q) {g : S → F} (hg : StronglyMeasurable g) :
    StronglyMeasurable fun z : ℝ × S => ∫ y, g y ∂Q z.1 z.2 := by
  let K : ProbabilityTheory.Kernel (ℝ × S) S := ⟨fun z => Q z.1 z.2, h.meas⟩
  have : ProbabilityTheory.IsFiniteKernel K := ⟨1, ENNReal.one_lt_top, fun z => h.mass _ _⟩
  exact hg.integral_kernel (κ := K)

private theorem few_exp {l : ℝ} (hl : 0 < l) :
    IntegrableOn (fun t : ℝ => Real.exp (-l * t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-l * t) = 1 / l :=
  ⟨integrableOn_exp_mul_Ioi (by linarith) 0, by
    rw [integral_exp_mul_Ioi (by linarith)]; simp [neg_div_neg_eq]⟩

/-- The integrand of the resolvent is integrable. -/
private theorem few_Rint (h : few_K Q) {l : ℝ} (hl : 0 < l) {g : S → F} (hg : StronglyMeasurable g)
    {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) (x : S) :
    IntegrableOn (fun t : ℝ => Real.exp (-l * t) • ∫ y, g y ∂Q t x) (Ioi 0) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  refine Integrable.mono' ((few_exp hl).1.mul_const M) ?_ (ae_of_all _ fun t => ?_)
  · exact ((by fun_prop : Continuous fun t : ℝ => Real.exp (-l * t)).stronglyMeasurable.smul
      ((few_sm h hg).comp_measurable measurable_prodMk_right)).aestronglyMeasurable
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (few_bd h hM0 hM t x) (Real.exp_pos _).le

/-- The resolvent is monotone and dominated. -/
private theorem few_Rmono (hP : few_K P) (hle : ∀ t x, Q t x ≤ P t x) {l : ℝ} (hl : 0 < l)
    {g : S → F}
    {f : S → ℝ} (hf : StronglyMeasurable f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M)
    (hgf : ∀ x, ‖g x‖ ≤ f x) (x : S) : ‖Rq Q l g x‖ ≤ Rq P l f x := by
  refine norm_integral_le_of_norm_le (few_Rint hP hl hf hM x) (ae_of_all _ fun t => ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact (norm_integral_le_of_norm_le ((few_int hP hf hM t x).mono_measure (hle t x))
    (ae_of_all _ hgf)).trans (integral_mono_measure (hle t x)
      (ae_of_all _ fun y => (norm_nonneg _).trans (hgf y)) (few_int hP hf hM t x))

private theorem few_Rbd (h : few_K Q) {l : ℝ} (hl : 0 < l) {g : S → F} {M : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) (x : S) : ‖Rq Q l g x‖ ≤ M / l := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  refine (norm_integral_le_of_norm_le ((few_exp hl).1.mul_const M)
    (ae_of_all _ fun t => ?_)).trans ?_
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (few_bd h hM0 hM t x) (Real.exp_pos _).le
  · rw [integral_mul_const, (few_exp hl).2]
    exact (by ring : 1 / l * M = M / l).le

private theorem few_Rsm (h : few_K Q) (l : ℝ) {g : S → F} (hg : StronglyMeasurable g) :
    StronglyMeasurable (Rq Q l g) := by
  have : StronglyMeasurable fun z : S × ℝ =>
      Real.exp (-l * z.2) • ∫ y, g y ∂Q z.2 z.1 :=
    ((by fun_prop : Measurable fun z : S × ℝ => Real.exp (-l * z.2)).stronglyMeasurable.smul
      ((few_sm h hg).comp_measurable measurable_swap))
  exact this.integral_prod_right'

/-- Linearity of the resolvent. -/
private theorem few_Rlin (h : few_K Q) {l : ℝ} (hl : 0 < l) {𝕜 : Type*} [RCLike 𝕜]
    {f g : S → 𝕜} (hf : Measurable f) (hg : Measurable g) {M N : ℝ} (hM : ∀ x, ‖f x‖ ≤ M)
    (hN : ∀ x, ‖g x‖ ≤ N) (a b : 𝕜) (x : S) :
    Rq Q l (fun y => a * f y + b * g y) x = a * Rq Q l f x + b * Rq Q l g x := by
  have h1 := few_Rint h hl hf.stronglyMeasurable hM x
  have h2 := few_Rint h hl hg.stronglyMeasurable hN x
  unfold Rq
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (h1.const_mul a) (h2.const_mul b)]
  congr 1 with t
  rw [integral_add ((few_int h hf.stronglyMeasurable hM t x).const_mul a)
    ((few_int h hg.stronglyMeasurable hN t x).const_mul b), integral_const_mul,
    integral_const_mul]
  simp only [RCLike.real_smul_eq_coe_mul]
  ring

/-- Integration against a mixture of measures. -/
private theorem few_bind {m m' : Measure S} [IsFiniteMeasure m] [IsFiniteMeasure m']
    {κ : S → Measure S} (hκ : Measurable κ) (h1 : ∀ x, κ x univ ≤ 1)
    (h : ∀ A, MeasurableSet A → m' A = ∫⁻ x, κ x A ∂m) {g : S → ℂ} (hg : Measurable g)
    {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) : ∫ y, g y ∂m' = ∫ x, ∫ y, g y ∂κ x ∂m := by
  let K : ProbabilityTheory.Kernel S S := ⟨κ, hκ⟩
  have : ProbabilityTheory.IsFiniteKernel K := ⟨1, ENNReal.one_lt_top, h1⟩
  have e : m' = (K ∘ₖ ProbabilityTheory.Kernel.const Unit m) () := by
    ext A hA
    rw [h A hA, ProbabilityTheory.Kernel.comp_apply' _ _ _ hA]
    rfl
  have hi : Integrable g m' := .of_bound hg.aestronglyMeasurable M (ae_of_all _ hM)
  rw [e] at hi ⊢
  exact ProbabilityTheory.Kernel.integral_comp hi

/-- Fubini for the resolvent. -/
private theorem few_swap (h : few_K P) {l : ℝ} (hl : 0 < l) {v : S → ℂ} (hv : Measurable v) {M : ℝ}
    (hM : ∀ x, ‖v x‖ ≤ M) (m : Measure S) [IsFiniteMeasure m] : ∫ y, Rq P l v y ∂m =
      ∫ t in Ioi (0 : ℝ), Real.exp (-l * t) • ∫ y, ∫ z, v z ∂P t y ∂m := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x₀⟩⟩
  · simp [Measure.eq_zero_of_isEmpty]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀)
  unfold Rq
  rw [integral_integral_swap]
  · simp only [integral_smul]
  · have h3 : Integrable (fun z : S × ℝ => Real.exp (-l * z.2) * M)
        (m.prod (volume.restrict (Ioi 0))) := by
      simpa using (integrable_const (1 : ℝ)).mul_prod ((few_exp hl).1.mul_const M)
    refine h3.mono' ?_ (ae_of_all _ fun z => ?_)
    · exact ((by fun_prop : Measurable fun z : S × ℝ =>
        Real.exp (-l * z.2)).stronglyMeasurable.smul ((few_sm h
        hv.stronglyMeasurable).comp_measurable measurable_swap)).aestronglyMeasurable
    · simp only [Function.uncurry, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (few_bd h hM0 hM _ _) (Real.exp_pos _).le

/-- A nonzero-eigenvalue eigenfunction of the resolvent is a nonzero-eigenvalue eigenfunction of
`P 1`. -/
private theorem res_eig {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : ℝ → S → Measure S} (hS : SG P) {l : ℝ} (hl : 0 < l) {v : S →ᵇ ℂ} {κ : ℂ}
    (hκ : κ ≠ 0) (hv : ∀ x, Rq P l v x = κ * v x) :
    ∃ κ' : ℂ, κ' ≠ 0 ∧ ∀ x, ∫ y, v y ∂P 1 x = κ' * v x := by
  have hK : few_K P := ⟨hS.meas, hS.mass⟩
  have hvm : Measurable v := v.continuous.measurable
  have hb := v.norm_coe_le_norm
  refine ⟨Complex.exp l * Complex.exp (-1 / κ), by simp, fun x => ?_⟩
  set H : ℝ → ℂ := fun t => Real.exp (-l * t) • ∫ y, v y ∂P t x with hH
  have hHi : IntegrableOn H (Ioi 0) := few_Rint hK hl hvm.stronglyMeasurable hb x
  have key : ∀ s, 0 ≤ s → κ * H s = ∫ t in Ioi s, H t := by
    intro s hs
    have := few_fin hK s x
    have h1 : κ * ∫ y, v y ∂P s x = ∫ y, Rq P l v y ∂P s x := by
      simp_rw [hv, integral_const_mul]
    have h2 : ∫ y, Rq P l v y ∂P s x =
        ∫ t in Ioi (0 : ℝ), Real.exp (-l * t) • ∫ y, v y ∂P (s + t) x := by
      rw [few_swap hK hl hvm hb]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have := few_fin hK (s + t) x
      rw [few_bind (m' := P (s + t) x) (m := P s x) (hS.meas.comp measurable_prodMk_left)
        (hS.mass t) (fun A hA => hS.semi s t hs (le_of_lt ht) x A hA) hvm hb]
      rfl
    have h4 := (measurePreserving_add_left volume s).setIntegral_preimage_emb
      (measurableEmbedding_addLeft s) H (Ioi s)
    rw [← h4]
    have h5 : (fun t => s + t) ⁻¹' Ioi s = Ioi 0 := by ext t; simp
    rw [h5, hH]
    simp only [Complex.real_smul]
    rw [mul_left_comm, h1, h2, ← integral_const_mul]
    congr 1 with t
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    ring_nf
  set H₁ : ℝ → ℂ := (Ioi 0).indicator H
  have hi : Integrable H₁ := (integrable_indicator_iff measurableSet_Ioi).2 hHi
  set Φ : ℝ → ℂ := fun s => κ * H 0 - ∫ t in (0 : ℝ)..s, H₁ t with hΦ
  have hc : Continuous Φ := continuous_const.sub
    (intervalIntegral.continuous_primitive (fun a b => hi.intervalIntegrable) 0)
  have hF : ∀ s, 0 ≤ s → Φ s = κ * H s := by
    intro s hs
    have e : ∫ t in (0 : ℝ)..s, H₁ t = ∫ t in Ioc 0 s, H t := by
      rw [intervalIntegral.integral_of_le hs]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht => indicator_of_mem ht.1 _
    simp only [hΦ]
    rw [key s hs, key 0 le_rfl, ← Ioc_union_Ioi_eq_Ioi hs, setIntegral_union
      (Set.disjoint_left.2 fun t h1 h2 => not_lt.2 (mem_Ioc.1 h1).2 h2) measurableSet_Ioi
      (hHi.mono_set Ioc_subset_Ioi_self) (hHi.mono_set (Ioi_subset_Ioi hs)), e]
    ring
  have hF2 : ∀ s, 0 ≤ s → Φ s = κ * H 0 - ∫ t in (0 : ℝ)..s, Φ t / κ := by
    intro s hs
    simp only [hΦ]
    congr 1
    rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have := hF t ht.1.le
    simp only [hΦ] at this
    simp only [this, H₁]
    rw [indicator_of_mem (mem_Ioi.2 ht.1)]
    field_simp
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (s / κ) *
      (κ * H 0 - ∫ t in (0 : ℝ)..s, Φ t / κ)) (Complex.exp (s / κ) * (1 / κ) *
      (κ * H 0 - ∫ t in (0 : ℝ)..s, Φ t / κ) + Complex.exp (s / κ) * (0 - Φ s / κ)) s := by
    intro s
    refine HasDerivAt.mul (((Complex.ofRealCLM.hasDerivAt (x := s)).div_const κ).cexp) ?_
    exact (hasDerivAt_const _ _).sub ((hc.div_const κ).integral_hasStrictDerivAt 0 s).hasDerivAt
  have hz := constant_of_has_deriv_right_zero (a := 0) (b := 1)
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s hs => by
      have := (hd s).hasDerivWithinAt (s := Ici s)
      rw [← hF2 s hs.1] at this
      convert this using 1
      ring) 1 (by simp)
  simp only [← hF2 1 zero_le_one, hF 1 zero_le_one] at hz
  simp only [hH, hS.zero x, integral_dirac' _ _ hvm.stronglyMeasurable, Complex.ofReal_one,
    one_div, Complex.ofReal_zero, zero_div, Complex.exp_zero, one_mul, mul_zero, mul_one,
    Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_neg, intervalIntegral.integral_same,
    sub_zero] at hz
  have h1 : Complex.exp (-(l : ℂ)) * ∫ y, v y ∂P 1 x = Complex.exp (-1 / κ) * v x := by
    refine mul_left_cancel₀ (mul_ne_zero (Complex.exp_ne_zero κ⁻¹) hκ) ?_
    rw [mul_assoc, hz, mul_mul_mul_comm, ← Complex.exp_add, neg_div, one_div, add_neg_cancel,
      Complex.exp_zero, one_mul]
  rw [mul_assoc, ← h1, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
    one_mul]

end

section

/-! The compactness argument for two almost invariant functions. -/

variable {S : Type*} [MeasurableSpace S] {Q P : ℝ → S → Measure S}

/-- The defect `(R_P - R_Q) 1`. -/
private def few_f (P Q : ℝ → S → Measure S) (l : ℝ) (x : S) : ℝ :=
  Rq P l (fun _ => (1 : ℝ)) x - Rq Q l (fun _ => (1 : ℝ)) x

private theorem few_diff (hP : few_K P) (hQ : few_K Q) (hle : ∀ t x, Q t x ≤ P t x) {l : ℝ}
    (hl : 0 < l) {g : S → ℂ} (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1) (x : S) :
    ‖Rq P l g x - Rq Q l g x‖ ≤ few_f P Q l x := by
  have h1 : ∀ x : S, ‖(1 : ℝ)‖ ≤ 1 := fun _ => by simp
  have m1 : StronglyMeasurable fun _ : S => (1 : ℝ) := stronglyMeasurable_const
  unfold few_f Rq
  rw [← integral_sub (few_Rint hP hl hg.stronglyMeasurable hb x)
    (few_Rint hQ hl hg.stronglyMeasurable hb x),
    ← integral_sub (few_Rint hP hl m1 h1 x) (few_Rint hQ hl m1 h1 x)]
  refine norm_integral_le_of_norm_le ((few_Rint hP hl m1 h1 x).sub (few_Rint hQ hl m1 h1 x))
    (ae_of_all _ fun t => ?_)
  rw [← smul_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have := few_fin hP t x
  have := few_fin hQ t x
  have e : P t x = Q t x + (P t x - Q t x) := by
    rw [add_comm, Measure.sub_add_cancel_of_le (hle t x)]
  have i1 := few_int hP hg.stronglyMeasurable hb t x
  have i2 := few_int hP m1 h1 t x
  rw [e] at i1 i2 ⊢
  rw [integral_add_measure i1.left_of_add_measure i1.right_of_add_measure,
    integral_add_measure i2.left_of_add_measure i2.right_of_add_measure, add_sub_cancel_left,
    add_sub_cancel_left]
  exact norm_integral_le_of_norm_le i2.right_of_add_measure (ae_of_all _ hb)

private theorem few_fm (hP : few_K P) (hQ : few_K Q) (l : ℝ) : Measurable (few_f P Q l) :=
  ((few_Rsm hP l stronglyMeasurable_const).sub (few_Rsm hQ l stronglyMeasurable_const)).measurable

private theorem few_fb (hP : few_K P) (hQ : few_K Q) {l : ℝ} (hl : 0 < l) (x : S) :
    ‖few_f P Q l x‖ ≤ 1 / l + 1 / l :=
  (norm_sub_le _ _).trans (add_le_add (few_Rbd hP hl (by simp) x) (few_Rbd hQ hl (by simp) x))

/-- Bound for `R_Q'` of a function controlled by the defect. -/
private theorem few_dom (hP : few_K P) (hQ : few_K Q) {Q' : ℝ → S → Measure S}
    (hle : ∀ t x, Q' t x ≤ P t x) {l : ℝ} (hl : 0 < l) {g : S → ℂ} {a b s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : ∀ x, ‖g x‖ ≤ a * few_f P Q l x + b) (hs : ∀ x, Rq P l (few_f P Q l) x ≤ s) (x : S) :
    ‖Rq Q' l g x‖ ≤ a * s + b / l := by
  have hm := few_fm hP hQ l
  have h1 := few_Rmono hP hle hl (f := fun x => a * few_f P Q l x + b * 1) (g := g)
    ((hm.const_mul a).add_const _).stronglyMeasurable (M := a * (1 / l + 1 / l) + b * 1)
    (fun x => (norm_add_le _ _).trans (by
      rw [norm_mul, Real.norm_of_nonneg ha, mul_one, Real.norm_of_nonneg hb]
      gcongr
      exact few_fb hP hQ hl x)) (fun x => by simpa using hg x) x
  rw [few_Rlin hP hl hm measurable_const (few_fb hP hQ hl) (N := 1) (by simp)] at h1
  have h2 := (le_abs_self _).trans (few_Rbd hP hl (g := fun _ => (1 : ℝ)) (M := 1) (by simp) x)
  calc _ ≤ _ := h1
    _ ≤ a * s + b * (1 / l) := by gcongr; exact hs x
    _ = _ := by ring

/-- Limits of almost invariant functions. -/
private theorem few_abs0 [TopologicalSpace S] (hP : few_K P) {Q : ℕ → ℝ → S → Measure S}
    (hQ : ∀ n, few_K (Q n)) (hle : ∀ n t x, Q n t x ≤ P t x) {l : ℝ} (hl : 0 < l)
    {w₁ w₂ : ℕ → S → ℂ}
    (hm₁ : ∀ n, Measurable (w₁ n)) (hm₂ : ∀ n, Measurable (w₂ n)) (hb₁ : ∀ n x, ‖w₁ n x‖ ≤ 1)
    (hb₂ : ∀ n x, ‖w₂ n x‖ ≤ 1) {k₁ k₂ β : ℕ → ℂ} {K₁ K₂ B : ℂ}
    (hk₁ : Tendsto k₁ atTop (𝓝 K₁)) (hk₂ : Tendsto k₂ atTop (𝓝 K₂))
    (hβ : Tendsto β atTop (𝓝 B)) {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 0))
    (h₁ : ∀ n x, ‖Rq (Q n) l (w₁ n) x - k₁ n * w₁ n x‖ ≤ σ n)
    (h₂ : ∀ n x, ‖Rq (Q n) l (w₂ n) x - (k₂ n * w₂ n x + β n * w₁ n x)‖ ≤ σ n)
    {y₁ y₂ : S →ᵇ ℂ} (hy₁m : Measurable y₁) (hy₂m : Measurable y₂)
    (hy₁ : ∀ n x, ‖Rq P l (w₁ n) x - y₁ x‖ ≤ σ n)
    (hy₂ : ∀ n x, ‖Rq P l (w₂ n) x - y₂ x‖ ≤ σ n)
    (hf : ∀ n x, Rq P l (few_f P (Q n) l) x ≤ σ n) {C : ℝ}
    (h4 : ∀ n a b s, (∀ x, ‖a * w₁ n x + b * w₂ n x‖ ≤ s) → ‖a‖ ≤ C * s ∧ ‖b‖ ≤ C * s)
    (hK₁ : K₁ ≠ 0) (hK₂ : K₂ ≠ 0) :
    (∀ x, Rq P l y₁ x = K₁ * y₁ x) ∧ (∀ x, Rq P l y₂ x = K₂ * y₂ x + B * y₁ x) ∧
      ∀ a b, (∀ x, a * y₁ x + b * y₂ x = 0) → a = 0 ∧ b = 0 := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x₀⟩⟩
  · refine ⟨fun x => hS.elim x, fun x => hS.elim x, fun a b _ => ?_⟩
    have := h4 0 a b 0 fun x => hS.elim x
    simpa using this
  have hσ0 : ∀ n, 0 ≤ σ n := fun n => (norm_nonneg _).trans (h₁ n x₀)
  have hR : ∀ {Q : ℝ → S → Measure S} (_ : few_K Q) {w : S → ℂ}, Measurable w →
      Measurable (Rq Q l w) := fun h _ hw => (few_Rsm h l hw.stronglyMeasurable).measurable
  -- the eigenvalue relations pass to the limit
  have E : ∀ (w : ℕ → S → ℂ) (y : S →ᵇ ℂ) (a b : ℕ → ℂ) (A B : ℂ), (∀ n, Measurable (w n)) →
      (∀ n x, ‖w n x‖ ≤ 1) → Measurable y → Tendsto a atTop (𝓝 A) → Tendsto b atTop (𝓝 B) →
      (∀ n x, ‖Rq (Q n) l (w n) x - (a n * w₁ n x + b n * w₂ n x)‖ ≤ σ n) →
      (∀ n x, ‖Rq P l (w n) x - y x‖ ≤ σ n) → ∀ x, Rq P l y x = A * y₁ x + B * y₂ x := by
    intro w y a b A B hwm hwb hym ha hb h h' x
    have t : ∀ u : ℕ → ℂ, ∀ v : ℂ, (∀ n, ‖u n - v‖ ≤ σ n) → Tendsto u atTop (𝓝 v) :=
      fun u v h => tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (fun _ => norm_nonneg _) h hσ)
    refine tendsto_nhds_unique (f := fun n => a n * Rq P l (w₁ n) x + b n * Rq P l (w₂ n) x) ?_
      ((ha.mul (t _ _ fun n => hy₁ n x)).add (hb.mul (t _ _ fun n => hy₂ n x)))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n => 1 * σ n + (2 * σ n) / l) (fun _ => norm_nonneg _)
      (fun n => ?_) ?_
    · have hv : ∀ x, ‖a n * w₁ n x + b n * w₂ n x‖ ≤ ‖a n‖ * 1 + ‖b n‖ * 1 := fun x =>
        (norm_add_le _ _).trans (by rw [norm_mul, norm_mul]; gcongr <;> simp [hb₁, hb₂])
      rw [← few_Rlin hP hl (hm₁ n) (hm₂ n) (hb₁ n) (hb₂ n)]
      have hvm : Measurable fun x => a n * w₁ n x + b n * w₂ n x :=
        ((hm₁ n).const_mul _).add ((hm₂ n).const_mul _)
      have e := few_Rlin hP hl hvm hym hv
        y.norm_coe_le_norm 1 (-1) x
      simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at e
      rw [← e]
      refine few_dom hP (hQ n) (fun _ _ => le_rfl) hl zero_le_one (by linarith [hσ0 n])
        (fun x => ?_) (hf n) x
      have e1 := few_diff hP (hQ n) (hle n) hl (hwm n) (hwb n) x
      have e2 := h n x
      have e3 := h' n x
      rw [← norm_neg] at e1 e2
      have := norm_add₃_le (a := -(Rq (Q n) l (w n) x - (a n * w₁ n x + b n * w₂ n x)))
        (b := -(Rq P l (w n) x - Rq (Q n) l (w n) x)) (c := Rq P l (w n) x - y x)
      refine le_trans (le_of_eq ?_) (this.trans (by linarith))
      congr 1
      ring
    · simpa using (hσ.const_mul 1).add ((hσ.const_mul 2).div_const l)
  refine ⟨fun x => ?_, fun x => ?_, fun a b hab => ?_⟩
  · simpa using E w₁ y₁ k₁ 0 K₁ 0 hm₁ hb₁ hy₁m hk₁ tendsto_const_nhds
      (fun n x => by simpa using h₁ n x) hy₁ x
  · rw [E w₂ y₂ β k₂ B K₂ hm₂ hb₂ hy₂m hβ hk₂
      (fun n x => by simpa [add_comm] using h₂ n x) hy₂ x, add_comm]
  -- independence
  set N : ℝ := ‖a‖ + ‖b‖ with hN
  have hN0 : 0 ≤ N := by positivity
  set p : ℕ → ℂ := fun n => a * k₁ n + b * β n with hp
  set q : ℕ → ℂ := fun n => b * k₂ n with hq
  have hpt : Tendsto p atTop (𝓝 (a * K₁ + b * B)) := (hk₁.const_mul a).add (hβ.const_mul b)
  have hqt : Tendsto q atTop (𝓝 (b * K₂)) := hk₂.const_mul b
  set s : ℕ → ℝ := fun n =>
    (N * σ n + N * σ n / l) + N * σ n / l + (‖p n‖ + ‖q n‖) * σ n with hs
  have hst : Tendsto (fun n => C * s n) atTop (𝓝 0) := by
    have h1 := hσ.const_mul N
    have := (((h1.add (h1.div_const l)).add (h1.div_const l)).add
      ((hpt.norm.add hqt.norm).mul hσ)).const_mul C
    simpa using this
  have key : ∀ n x, ‖(p n * k₁ n + q n * β n) * w₁ n x + (q n * k₂ n) * w₂ n x‖ ≤ s n := by
    intro n x
    have hx : ∀ x, ‖a * w₁ n x + b * w₂ n x‖ ≤ N := fun x => (norm_add_le _ _).trans (by
      rw [norm_mul, norm_mul]
      nlinarith [norm_nonneg a, norm_nonneg b, hb₁ n x, hb₂ n x])
    have hv : ∀ x, ‖p n * w₁ n x + q n * w₂ n x‖ ≤ ‖p n‖ + ‖q n‖ := fun x =>
      (norm_add_le _ _).trans (by
        rw [norm_mul, norm_mul]
        nlinarith [norm_nonneg (p n), norm_nonneg (q n), hb₁ n x, hb₂ n x])
    have hzm : Measurable fun x => a * w₁ n x + b * w₂ n x :=
      ((hm₁ n).const_mul a).add ((hm₂ n).const_mul b)
    have hvm : Measurable fun x => p n * w₁ n x + q n * w₂ n x :=
      ((hm₁ n).const_mul _).add ((hm₂ n).const_mul _)
    set ζ := Rq (Q n) l (fun x => a * w₁ n x + b * w₂ n x) with hζ
    have eζ : ∀ x, ζ x = a * Rq (Q n) l (w₁ n) x + b * Rq (Q n) l (w₂ n) x :=
      few_Rlin (hQ n) hl (hm₁ n) (hm₂ n) (hb₁ n) (hb₂ n) a b
    have hab2 : ∀ (u v : ℂ) (r : ℝ), ‖u‖ ≤ r → ‖v‖ ≤ r → ‖a * u + b * v‖ ≤ N * r :=
      fun u v r hu hv => (norm_add_le _ _).trans (by
        rw [norm_mul, norm_mul, hN, add_mul]
        gcongr)
    have g1 : ∀ x, ‖ζ x - (p n * w₁ n x + q n * w₂ n x)‖ ≤ N * σ n := fun x => by
      refine le_trans (le_of_eq ?_) (hab2 _ _ _ (h₁ n x) (h₂ n x))
      rw [eζ]
      congr 1
      ring
    have g2 : ∀ x, ‖ζ x‖ ≤ N * few_f P (Q n) l x + N * σ n := fun x => by
      have t : ∀ w : S → ℂ, Measurable w → (∀ x, ‖w x‖ ≤ 1) → ∀ y : ℂ,
          ‖Rq P l w x - y‖ ≤ σ n → ‖Rq (Q n) l w x - y‖ ≤ few_f P (Q n) l x + σ n := by
        intro w hw hb y hy
        have := few_diff hP (hQ n) (hle n) hl hw hb x
        rw [norm_sub_rev] at this
        exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add this hy)
      rw [← mul_add]
      refine le_trans (le_of_eq ?_) (hab2 _ _ _ (t _ (hm₁ n) (hb₁ n) _ (hy₁ n x))
        (t _ (hm₂ n) (hb₂ n) _ (hy₂ n x)))
      rw [eζ]
      congr 1
      linear_combination hab x
    have g3 := few_dom hP (hQ n) (hle n) hl hN0 (mul_nonneg hN0 (hσ0 n)) g2 (hf n) x
    have g4 := few_Rbd (hQ n) hl g1 x
    have e := few_Rlin (hQ n) hl (hR (hQ n) hzm) hvm (few_Rbd (hQ n) hl hx) hv 1 (-1) x
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at e
    rw [e, few_Rlin (hQ n) hl (hm₁ n) (hm₂ n) (hb₁ n) (hb₂ n), norm_sub_rev] at g4
    have g5 : ‖p n * (Rq (Q n) l (w₁ n) x - k₁ n * w₁ n x)‖ ≤ ‖p n‖ * σ n := by
      rw [norm_mul]; gcongr; exact h₁ n x
    have g6 : ‖q n * (Rq (Q n) l (w₂ n) x - (k₂ n * w₂ n x + β n * w₁ n x))‖ ≤ ‖q n‖ * σ n := by
      rw [norm_mul]; gcongr; exact h₂ n x
    rw [← norm_neg] at g5 g6
    have g7 := norm_add₄_le.trans (add_le_add (add_le_add (add_le_add g3 g4) g5) g6)
    refine le_trans (le_of_eq ?_) (g7.trans (le_of_eq ?_))
    · congr 1
      ring
    · simp only [hs]
      ring
  have hB := squeeze_zero_norm (fun n => (h4 n _ _ _ (key n)).2) hst
  have hA := squeeze_zero_norm (fun n => (h4 n _ _ _ (key n)).1) hst
  have b0 : b = 0 := by simpa [hK₂] using tendsto_nhds_unique hB (hqt.mul hk₂)
  have a0 := tendsto_nhds_unique hA ((hpt.mul hk₁).add (hqt.mul hβ))
  exact ⟨by simpa [b0, hK₁] using a0, b0⟩

end

section

section pre

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {P : ℝ → S → Measure S}

private theorem pre_fin (hS : SG P) (t : ℝ) (x : S) : IsFiniteMeasure (P t x) :=
  ⟨(hS.mass t x).trans_lt ENNReal.one_lt_top⟩

private theorem pre_real (hS : SG P) (t : ℝ) (x : S) : (P t x).real univ ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top (hS.mass t x)

private theorem pre_integrable (hS : SG P) {f : S → ℂ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ x, ‖f x‖ ≤ C) (t : ℝ) (x : S) : Integrable f (P t x) :=
  have := pre_fin hS t x
  .of_bound hf.aestronglyMeasurable C (.of_forall hb)

private theorem pre_le (hS : SG P) {f : S → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) (t : ℝ) (x : S) : ‖∫ y, f y ∂P t x‖ ≤ C :=
  have := pre_fin hS t x
  (norm_integral_le_of_norm_le_const (.of_forall hb)).trans
    (mul_le_of_le_one_right hC (pre_real hS t x))

/-- Joint measurability of the action of the kernels. -/
private theorem pre_meas (hS : SG P) {f : S → ℂ} (hf : Measurable f) :
    StronglyMeasurable fun z : ℝ × S => ∫ y, f y ∂P z.1 z.2 := by
  let κ : ProbabilityTheory.Kernel (ℝ × S) S := ⟨fun z => P z.1 z.2, hS.meas⟩
  have : ProbabilityTheory.IsFiniteKernel κ :=
    ⟨1, ENNReal.one_lt_top, fun z => hS.mass z.1 z.2⟩
  exact StronglyMeasurable.integral_kernel (κ := κ) hf.stronglyMeasurable

/-- The semigroup property for integrals. -/
private theorem pre_semi (hS : SG P) {f : S → ℂ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ x, ‖f x‖ ≤ C) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : S) :
    ∫ y, f y ∂P (s + t) x = ∫ y, ∫ z, f z ∂P t y ∂P s x := by
  let κ (t : ℝ) : ProbabilityTheory.Kernel S S := ⟨P t, hS.meas.comp measurable_prodMk_left⟩
  have h : P (s + t) x = ProbabilityTheory.Kernel.comp (κ t) (κ s) x := by
    ext A hA
    rw [ProbabilityTheory.Kernel.comp_apply' _ _ _ hA, hS.semi s t hs ht x A hA]
    rfl
  rw [h]
  exact ProbabilityTheory.Kernel.integral_comp (h ▸ pre_integrable hS hf hb (s + t) x)

/-- Equicontinuity for complex functions with a common bound. -/
private theorem pre_equi (hS : SG P) {T : ℝ} (hT : 0 < T) (x₀ : S) {C ε : ℝ} (hC : 0 < C)
    (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∀ t, T ≤ t → ∀ h : S → ℂ, Measurable h → (∀ y, ‖h y‖ ≤ C) →
      ‖(∫ y, h y ∂P t x) - ∫ y, h y ∂P t x₀‖ ≤ ε := by
  filter_upwards [hS.equi T hT x₀ (ε / (2 * C)) (by positivity)] with x hx t ht h hm hb
  have key (g : S → ℝ) (hg : Measurable g) (hgb : ∀ y, |g y| ≤ C) :
      |(∫ y, g y ∂P t x) - ∫ y, g y ∂P t x₀| ≤ ε / 2 := by
    have := hx t ht (fun y => g y / C) (hg.div_const C) fun y => by
      rw [abs_div, abs_of_pos hC]
      exact div_le_one_of_le₀ (hgb y) hC.le
    rw [integral_div, integral_div, ← sub_div, abs_div, abs_of_pos hC, div_le_iff₀ hC] at this
    exact this.trans_eq (by field_simp)
  have hi := pre_integrable hS hm hb t
  have h1 := key (fun y => (h y).re) (by fun_prop) fun y => (Complex.abs_re_le_norm _).trans (hb y)
  have h2 := key (fun y => (h y).im) (by fun_prop) fun y => (Complex.abs_im_le_norm _).trans (hb y)
  have e1 (x) : ∫ y, (h y).re ∂P t x = (∫ y, h y ∂P t x).re := integral_re (hi x)
  have e2 (x) : ∫ y, (h y).im ∂P t x = (∫ y, h y ∂P t x).im := integral_im (hi x)
  rw [e1, e1, ← Complex.sub_re] at h1
  rw [e2, e2, ← Complex.sub_im] at h2
  linarith [Complex.norm_le_abs_re_add_abs_im ((∫ y, h y ∂P t x) - ∫ y, h y ∂P t x₀)]

omit [MeasurableSpace S] in
/-- Arzelà–Ascoli for sequences on a locally compact second countable space. -/
private theorem pre_ascoli [LocallyCompactSpace S] [SecondCountableTopology S] {u : ℕ → S → ℂ}
    {C : ℝ}
    (hu : Equicontinuous u) (hb : ∀ n x, ‖u n x‖ ≤ C) :
    ∃ (s : ℕ → ℕ) (g : C(S, ℂ)), StrictMono s ∧ (∀ x, ‖g x‖ ≤ C) ∧
      ∀ K, IsCompact K → TendstoUniformlyOn (fun n => u (s n)) g atTop K := by
  let F : ℕ → C(S, ℂ) := fun n => ⟨u n, hu.continuous n⟩
  have hc : IsCompact (closure (range F)) := by
    have : T2Space (UniformOnFun S ℂ {K | IsCompact K}) :=
      UniformOnFun.t2Space_of_covering (sUnion_eq_univ_iff.2 fun x => ⟨{x}, by simp⟩)
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (F := DFunLike.coe)
      (𝔖 := {K : Set S | IsCompact K}) (fun K hK => hK)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
      (fun K _ => Equicontinuous.equicontinuousOn ?_ K) fun K _ x _ =>
      ⟨Metric.closedBall 0 C, isCompact_closedBall 0 C, forall_mem_range.2 fun n => by
        simpa using! hb n x⟩
    refine fun x U hU => (hu x U hU).mono fun y hy => ?_
    rintro ⟨_, n, rfl⟩
    exact hy n
  obtain ⟨g, -, s, hs, hg⟩ := hc.tendsto_subseq fun n => subset_closure (mem_range_self (f := F) n)
  have h := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hg
  refine ⟨s, g, hs, fun x => ?_, h⟩
  exact le_of_tendsto ((h {x} isCompact_singleton).tendsto_at rfl).norm
    (.of_forall fun n => hb _ x)

/-- By tightness the kernels map locally uniform convergence to uniform convergence. -/
private theorem pre_tight [BorelSpace S] [T2Space S] (hS : SG P) {t : ℝ} (ht : 0 < t)
    {u : ℕ → S → ℂ}
    {g : C(S, ℂ)} {C : ℝ} (hC : 0 < C) (hm : ∀ n, Measurable (u n)) (hb : ∀ n x, ‖u n x‖ ≤ C)
    (hg : ∀ x, ‖g x‖ ≤ C) (h : ∀ K, IsCompact K → TendstoUniformlyOn u g atTop K) :
    TendstoUniformly (fun n x => ∫ y, u n y ∂P t x) (fun x => ∫ y, g y ∂P t x) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨K, hK, hKt⟩ := hS.tight t ht (ε / (8 * C)) (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h K hK) (ε / 2) (by positivity)] with n hn x
  have := pre_fin hS t x
  have hKm := hK.measurableSet.compl
  have h1 : ‖∫ y, (g y - u n y) ∂P t x‖ ≤
      ∫ y, (ε / 2 + Kᶜ.indicator (fun _ => 2 * C) y) ∂P t x := by
    refine norm_integral_le_of_norm_le (.add (integrable_const _)
      ((integrable_const _).indicator hKm)) (.of_forall fun y => ?_)
    by_cases hy : y ∈ K
    · simpa [hy, dist_eq_norm] using (hn y hy).le
    · have := (norm_sub_le (g y) (u n y)).trans (add_le_add (hg y) (hb n y))
      simp only [indicator_of_mem (mem_compl hy)]
      linarith
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hKm),
    integral_indicator_const _ hKm, integral_const,
    integral_sub (pre_integrable hS g.continuous.measurable hg t x)
      (pre_integrable hS (hm n) (hb n) t x)] at h1
  have h2 : (P t x).real Kᶜ ≤ ε / (8 * C) := ENNReal.toReal_le_of_le_ofReal (by positivity) (hKt x)
  have h3 : (P t x).real Kᶜ * (2 * C) ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by field_simp; norm_num)
  have h4 := mul_le_of_le_one_left (half_pos hε).le (pre_real hS t x)
  rw [dist_eq_norm]
  simp only [smul_eq_mul] at h1
  linarith

/-- The kernels map bounded functions to continuous functions. -/
private theorem pre_cont (hS : SG P) {t : ℝ} (ht : 0 < t) {f : ℕ → S → ℂ} {C : ℝ} (hC : 0 < C)
    (hf : ∀ n, Measurable (f n)) (hb : ∀ n x, ‖f n x‖ ≤ C) :
    Equicontinuous fun n x => ∫ y, f n y ∂P t x := by
  intro x₀
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  filter_upwards [pre_equi hS ht x₀ hC (half_pos hε)] with x hx n
  rw [dist_comm, dist_eq_norm]
  exact (hx t le_rfl (f n) (hf n) (hb n)).trans_lt (half_lt_self hε)

end pre

section SGsec

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [T2Space S]
  [LocallyCompactSpace S] [SecondCountableTopology S] {P : ℝ → S → Measure S}

/-- Images of the unit ball of bounded measurable functions are relatively compact. -/
private theorem precompact (hS : SG P) {t : ℝ} (ht : 0 < t) {f : ℕ → S → ℂ}
    (hf : ∀ n, Measurable (f n)) (hb : ∀ n x, ‖f n x‖ ≤ 1) :
    ∃ (s : ℕ → ℕ) (g : S →ᵇ ℂ), StrictMono s ∧
      TendstoUniformly (fun n x => ∫ y, f (s n) y ∂P t x) g atTop := by
  have ht2 := half_pos ht
  have hu := pre_cont hS ht2 one_pos hf hb
  obtain ⟨s, g, hs, hg, h⟩ := pre_ascoli hu fun n x => pre_le hS zero_le_one (hb n) _ x
  have h1 := pre_tight hS ht2 one_pos (fun n => (hu.continuous (s n)).measurable)
    (fun n x => pre_le hS zero_le_one (hb (s n)) _ x) hg h
  simp only [← pre_semi hS (hf _) (hb _) ht2.le ht2.le, add_halves] at h1
  refine ⟨s, .ofNormedAddCommGroup _ (h1.continuous (.of_forall fun n =>
    (pre_cont hS ht one_pos hf hb).continuous (s n))) 1 (pre_le hS zero_le_one hg _), hs, h1⟩

end SGsec

end

section

section pre

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {P : ℝ → S → Measure S}

private theorem pre_exp {l : ℝ} (hl : 0 < l) (C : ℝ) :
    IntegrableOn (fun t => Real.exp (-l * t) * C) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hl) 0).mul_const C

private theorem pre_jm (hS : SG P) (l : ℝ) {f : S → ℂ} (hf : Measurable f) :
    StronglyMeasurable fun z : S × ℝ => Real.exp (-l * z.2) • ∫ y, f y ∂P z.2 z.1 :=
  (by fun_prop : Measurable fun z : S × ℝ => Real.exp (-l * z.2)).stronglyMeasurable.smul
    ((pre_meas hS hf).comp_measurable measurable_swap)

private theorem pre_int (hS : SG P) {l : ℝ} (hl : 0 < l) {f : S → ℂ} (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) (x : S) :
    IntegrableOn (fun t => Real.exp (-l * t) • ∫ y, f y ∂P t x) (Ioi 0) := by
  refine (pre_exp hl 1).mono' ((pre_jm hS l hf).comp_measurable
    (measurable_prodMk_left (x := x))).aestronglyMeasurable (.of_forall fun t => ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (pre_le hS zero_le_one hb t x) (Real.exp_pos _).le

private theorem pre_Rq_le (hS : SG P) {l : ℝ} (hl : 0 < l) {f : S → ℂ} (hb : ∀ x, ‖f x‖ ≤ 1)
    (x : S) :
    ‖Rq P l f x‖ ≤ 1 / l := by
  refine (norm_integral_le_of_norm_le (pre_exp hl 1) (.of_forall fun t => ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (pre_le hS zero_le_one hb t x) (Real.exp_pos _).le
  · simp only [mul_one]
    rw [integral_exp_mul_Ioi (neg_lt_zero.2 hl)]
    simp

private theorem pre_Rq_meas (hS : SG P) {l : ℝ} {f : S → ℂ} (hf : Measurable f) :
    Measurable (Rq P l f) :=
  (pre_jm hS l hf).integral_prod_right'.measurable

/-- Splitting the resolvent at a small time. -/
private theorem pre_split (hS : SG P) {l : ℝ} (hl : 0 < l) {f : S → ℂ} (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) (x : S) :
    ‖Rq P l f x - Real.exp (-l * ε) • ∫ y, Rq P l f y ∂P ε x‖ ≤ ε := by
  have hfin := pre_fin hS ε x
  have hi := pre_int hS hl hf hb x
  have h1 : Real.exp (-l * ε) • ∫ y, Rq P l f y ∂P ε x =
      ∫ t in Ioi ε, Real.exp (-l * t) • ∫ y, f y ∂P t x := by
    have e := (measurePreserving_add_left volume ε).setIntegral_preimage_emb
      (measurableEmbedding_addLeft ε) (fun t => Real.exp (-l * t) • ∫ y, f y ∂P t x) (Ioi ε)
    rw [← e, preimage_const_add_Ioi, sub_self]
    simp only [Rq]
    rw [integral_integral_swap, ← integral_smul]
    · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [integral_smul, smul_smul, ← Real.exp_add, ← mul_add,
        pre_semi hS hf hb hε.le (le_of_lt ht)]
    · refine Integrable.mono' (g := fun z : S × ℝ => 1 * (Real.exp (-l * z.2) * 1))
        ((integrable_const 1).mul_prod (pre_exp hl 1)) (pre_jm hS l hf).aestronglyMeasurable
        (.of_forall fun z => ?_)
      rw [one_mul, Function.uncurry, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (pre_le hS zero_le_one hb _ _) (Real.exp_pos _).le
  have h2 : Rq P l f x = (∫ t in Ioc 0 ε, Real.exp (-l * t) • ∫ y, f y ∂P t x) +
      ∫ t in Ioi ε, Real.exp (-l * t) • ∫ y, f y ∂P t x := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hε.le)),
      Ioc_union_Ioi_eq_Ioi hε.le, Rq]
  rw [h1, h2, add_sub_cancel_right]
  refine (norm_setIntegral_le_of_norm_le_const (C := 1) (by simp) fun t ht => ?_).trans ?_
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by
      nlinarith [ht.1]))).trans (pre_le hS zero_le_one hb t x)
  · simp [hε.le]

end pre

section SGsec

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [T2Space S]
  [LocallyCompactSpace S] [SecondCountableTopology S] {P : ℝ → S → Measure S}

/-- The same for the resolvent. -/
private theorem res_precompact (hS : SG P) {l : ℝ} (hl : 0 < l) {f : ℕ → S → ℂ}
    (hf : ∀ n, Measurable (f n)) (hb : ∀ n x, ‖f n x‖ ≤ 1) :
    ∃ (s : ℕ → ℕ) (g : S →ᵇ ℂ), StrictMono s ∧
      TendstoUniformly (fun n x => Rq P l (f (s n)) x) g atTop := by
  have hl' := one_div_pos.2 hl
  have hm n := pre_Rq_meas hS (l := l) (hf n)
  have hB n := pre_Rq_le hS hl (hb n)
  have key {ε : ℝ} (hε : 0 < ε) {a b A B : ℂ} (ha : ‖a - Real.exp (-l * ε) • A‖ ≤ ε)
      (hb : ‖b - Real.exp (-l * ε) • B‖ ≤ ε) (hAB : ‖A - B‖ ≤ ε) : ‖a - b‖ ≤ 3 * ε := by
    have h1 : ‖Real.exp (-l * ε) • (A - B)‖ ≤ ε := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.2 (by nlinarith))).trans hAB
    calc ‖a - b‖ = ‖(a - Real.exp (-l * ε) • A) - (b - Real.exp (-l * ε) • B) +
          Real.exp (-l * ε) • (A - B)‖ := by rw [smul_sub]; congr 1; abel
      _ ≤ ε + ε + ε := norm_add_le_of_le (norm_sub_le_of_le ha hb) h1
      _ = 3 * ε := by ring
  have hu : Equicontinuous fun n => Rq P l (f n) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have hε' : 0 < ε / 4 := by positivity
    filter_upwards [pre_equi hS hε' x₀ hl' hε'] with x hx n
    rw [dist_comm, dist_eq_norm]
    have := key hε' (pre_split hS hl (hf n) (hb n) hε' x) (pre_split hS hl (hf n) (hb n) hε' x₀)
      (hx _ le_rfl _ (hm n) (hB n))
    linarith
  obtain ⟨s, g, hs, hg, h⟩ := pre_ascoli hu hB
  refine ⟨s, .ofNormedAddCommGroup g g.continuous _ hg, hs, ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hε' : 0 < ε / 4 := by positivity
  have ht := pre_tight hS hε' hl' (fun n => hm (s n)) (fun n => hB (s n)) hg h
  have hlim (x : S) : ‖g x - Real.exp (-l * (ε / 4)) • ∫ y, g y ∂P (ε / 4) x‖ ≤ ε / 4 :=
    le_of_tendsto (((h {x} isCompact_singleton).tendsto_at rfl).sub
      ((ht.tendsto_at x).const_smul _)).norm
      (.of_forall fun n => pre_split hS hl (hf _) (hb _) hε' x)
  filter_upwards [Metric.tendstoUniformly_iff.1 ht _ hε'] with n hn x
  rw [dist_eq_norm]
  have := key hε' (hlim x) (pre_split hS hl (hf (s n)) (hb (s n)) hε' x)
    (by simpa only [dist_eq_norm] using (hn x).le)
  exact this.trans_lt (by linarith)

end SGsec

end

section

/-! Extraction of limits and the contradiction with the Perron data. -/

variable {S : Type*} [MeasurableSpace S] {Q P : ℝ → S → Measure S}

private theorem few_Rof (P : ℝ → S → Measure S) (l : ℝ) (g : S → ℝ) (x : S) :
    Rq P l (fun y => (g y : ℂ)) x = ((Rq P l g x : ℝ) : ℂ) := by
  unfold Rq
  rw [← integral_complex_ofReal]
  congr 1 with t
  rw [integral_complex_ofReal, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]

private theorem few_Rt (hP : few_K P) {l : ℝ} (hl : 0 < l) {g : ℕ → S → ℝ}
    (hg : ∀ n, Measurable (g n))
    {M : ℝ} (hM : ∀ n x, ‖g n x‖ ≤ M) (h : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 0)) (x : S) :
    Tendsto (fun n => Rq P l (g n) x) atTop (𝓝 0) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 x)
  have h0 : ∫ t in Ioi (0 : ℝ), Real.exp (-l * t) • ∫ _, (0 : ℝ) ∂P t x = 0 := by simp
  rw [← h0]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (few_Rint hP hl (hg n).stronglyMeasurable (hM n) x).aestronglyMeasurable)
    ((few_exp hl).1.mul_const M) (fun n => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (few_bd hP hM0 (hM n) t x) (Real.exp_pos _).le
  · have := few_fin hP t x
    exact (tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (hg n).aestronglyMeasurable) (integrable_const M)
      (fun n => ae_of_all _ (hM n)) (ae_of_all _ h)).const_smul _

private theorem few_ft (hP : few_K P) {Q : ℕ → ℝ → S → Measure S} (hQ : ∀ n, few_K (Q n))
    (hQt : ∀ t x, Tendsto (fun n => Q n t x univ) atTop (𝓝 (P t x univ))) {l : ℝ} (hl : 0 < l)
    (x : S) : Tendsto (fun n => few_f P (Q n) l x) atTop (𝓝 0) := by
  have m1 : StronglyMeasurable fun _ : S => (1 : ℝ) := stronglyMeasurable_const
  have h1 : ∀ x : S, ‖(1 : ℝ)‖ ≤ 1 := fun _ => by simp
  have : Tendsto (fun n => Rq (Q n) l (fun _ => (1 : ℝ)) x) atTop
      (𝓝 (Rq P l (fun _ => (1 : ℝ)) x)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (few_Rint (hQ n) hl m1 h1 x).aestronglyMeasurable)
      ((few_exp hl).1.mul_const 1) (fun n => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
    · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (few_bd (hQ n) zero_le_one h1 t x) (Real.exp_pos _).le
    · have := few_fin hP t x
      simp only [integral_const, smul_eq_mul, mul_one]
      exact ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (hQt t x)).const_mul _
  simpa [few_f] using this.const_sub (Rq P l (fun _ => (1 : ℝ)) x)

omit [MeasurableSpace S] in
private theorem few_unif {F : ℕ → S → ℂ} {f : S → ℂ} (h : TendstoUniformly F f atTop) {M : ℝ}
    (hM : ∀ n x, ‖F n x - f x‖ ≤ M) :
    ∃ σ : ℕ → ℝ, Tendsto σ atTop (𝓝 0) ∧ ∀ n x, ‖F n x - f x‖ ≤ σ n := by
  refine ⟨fun n => ⨆ x, ‖F n x - f x‖, ?_, fun n x =>
    le_ciSup (f := fun x => ‖F n x - f x‖) ⟨M, by rintro _ ⟨x, rfl⟩; exact hM n x⟩ x⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 h (ε / 2) (by positivity))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _)]
  refine (Real.iSup_le (fun x => ?_) (by positivity)).trans_lt (half_lt_self hε)
  rw [← dist_eq_norm, dist_comm]
  exact (hN n hn x).le

variable [TopologicalSpace S] [BorelSpace S] [T2Space S]
  [LocallyCompactSpace S] [SecondCountableTopology S]

/-- Two almost invariant functions with large eigenvalues contradict `hno`. -/
private theorem few_abs (hS : SG P) {Q : ℕ → ℝ → S → Measure S} (hQ : ∀ n, few_K (Q n))
    (hle : ∀ n t x, Q n t x ≤ P t x)
    (hQt : ∀ t x, Tendsto (fun n => Q n t x univ) atTop (𝓝 (P t x univ))) {l : ℝ} (hl : 0 < l)
    {μ : Measure S} [IsFiniteMeasure μ] {ρ : ℂ}
    (hρ : ∀ v : S →ᵇ ℂ, ∫ x, Rq P l v x ∂μ = ρ * ∫ x, v x ∂μ)
    (hno : ∀ (v : S →ᵇ ℂ) (κ : ℂ), κ ≠ 0 → ∫ y, v y ∂μ = 0 →
      (∀ x, Rq P l v x = κ * v x) → v = 0) {w₁ w₂ : ℕ → S → ℂ}
    (hm₁ : ∀ n, Measurable (w₁ n)) (hm₂ : ∀ n, Measurable (w₂ n)) (hb₁ : ∀ n x, ‖w₁ n x‖ ≤ 1)
    (hb₂ : ∀ n x, ‖w₂ n x‖ ≤ 1) {k₁ k₂ β : ℕ → ℂ} {δ T : ℝ} (hδ : 0 < δ)
    (hk₁ : ∀ n, δ ≤ ‖k₁ n‖) (hk₂ : ∀ n, δ ≤ ‖k₂ n‖) (hT₁ : ∀ n, ‖k₁ n‖ ≤ T)
    (hT₂ : ∀ n, ‖k₂ n‖ ≤ T) (hT₃ : ∀ n, ‖β n‖ ≤ T) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (h₁ : ∀ n x, ‖Rq (Q n) l (w₁ n) x - k₁ n * w₁ n x‖ ≤ ε n)
    (h₂ : ∀ n x, ‖Rq (Q n) l (w₂ n) x - (k₂ n * w₂ n x + β n * w₁ n x)‖ ≤ ε n) {C : ℝ}
    (h4 : ∀ n a b s, (∀ x, ‖a * w₁ n x + b * w₂ n x‖ ≤ s) → ‖a‖ ≤ C * s ∧ ‖b‖ ≤ C * s) :
    False := by
  have hP : few_K P := ⟨hS.meas, hS.mass⟩
  have hfm := fun n => few_fm hP (hQ n) l
  have hfb := fun n => few_fb hP (hQ n) hl
  -- the limits
  obtain ⟨s₁, y₁, hs₁, hy₁⟩ := res_precompact hS hl hm₁ hb₁
  obtain ⟨s₂, y₂, hs₂, hy₂⟩ := res_precompact hS hl (fun n => hm₂ (s₁ n)) (fun n => hb₂ (s₁ n))
  obtain ⟨s₃, y₃, hs₃, hy₃⟩ := res_precompact hS hl
    (f := fun n x => ((l / 2 * few_f P (Q (s₁ (s₂ n))) l x : ℝ) : ℂ))
    (fun n => Complex.measurable_ofReal.comp ((hfm _).const_mul _)) (fun n x => by
      rw [Complex.norm_real, norm_mul, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ l / 2 * (1 / l + 1 / l) := by gcongr; exact hfb _ x
        _ = 1 := by field_simp; norm_num)
  obtain ⟨K, -, s₄, hs₄, hK⟩ := tendsto_subseq_of_bounded
    (x := fun n => (k₁ (s₁ (s₂ (s₃ n))), k₂ (s₁ (s₂ (s₃ n))), β (s₁ (s₂ (s₃ n)))))
    (Metric.isBounded_closedBall (x := (0 : ℂ × ℂ × ℂ)) (r := T)) (fun n => by
      simp [Prod.norm_def, hT₁, hT₂, hT₃])
  have ht₄ := hs₄.tendsto_atTop
  have ht₃ := hs₃.tendsto_atTop.comp ht₄
  have ht₂ := hs₂.tendsto_atTop.comp ht₃
  have ht := hs₁.tendsto_atTop.comp ht₂
  set s : ℕ → ℕ := s₁ ∘ s₂ ∘ s₃ ∘ s₄ with hs
  have hRc : ∀ n x, Rq P l (fun x => ((l / 2 * few_f P (Q (s₁ (s₂ n))) l x : ℝ) : ℂ)) x =
      ((l / 2 * Rq P l (few_f P (Q (s₁ (s₂ n))) l) x : ℝ) : ℂ) := fun n x => by
    rw [few_Rof]
    have := few_Rlin hP hl (hfm (s₁ (s₂ n))) (measurable_const (a := (0 : ℝ))) (hfb _)
      (N := 0) (by simp) (l / 2) 0 x
    simp only [mul_zero, add_zero, zero_mul] at this
    exact congrArg _ this
  have hy₃0 : ∀ x, y₃ x = 0 := fun x => by
    refine tendsto_nhds_unique (hy₃.tendsto_at x) ?_
    simp only [hRc]
    have := (few_Rt hP hl (fun n => hfm (s₁ (s₂ (s₃ n)))) (fun n => hfb _) (fun x =>
      (few_ft hP hQ hQt hl x).comp ((hs₁.comp hs₂).comp hs₃).tendsto_atTop) x).const_mul (l / 2)
    rw [mul_zero] at this
    exact (Complex.continuous_ofReal.tendsto' _ _ Complex.ofReal_zero).comp this
  have hbd : ∀ (g : S → ℂ) (y : S →ᵇ ℂ), (∀ x, ‖g x‖ ≤ 1) → ∀ x,
      ‖Rq P l g x - y x‖ ≤ 1 / l + ‖y‖ := fun g y hg x =>
    (norm_sub_le _ _).trans (add_le_add (few_Rbd hP hl hg x) (y.norm_coe_le_norm x))
  obtain ⟨σ₁, hσ₁, hz₁⟩ := few_unif hy₁ fun n => hbd _ y₁ (hb₁ _)
  obtain ⟨σ₂, hσ₂, hz₂⟩ := few_unif hy₂ fun n => hbd _ y₂ (hb₂ _)
  obtain ⟨σ₃, hσ₃, hz₃⟩ := few_unif hy₃ (M := 1 / l + ‖y₃‖) fun n => hbd _ y₃ (fun x => by
      rw [Complex.norm_real, norm_mul, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ l / 2 * (1 / l + 1 / l) := by gcongr; exact hfb _ x
        _ = 1 := by field_simp; norm_num)
  set σ : ℕ → ℝ := fun n => |ε (s n)| + |σ₁ (s₂ (s₃ (s₄ n)))| + |σ₂ (s₃ (s₄ n))| +
    2 / l * |σ₃ (s₄ n)| with hσd
  have hσ : Tendsto σ atTop (𝓝 0) := by
    have := (((hε.comp ht).abs.add (hσ₁.comp ht₂).abs).add (hσ₂.comp ht₃).abs).add
      ((hσ₃.comp ht₄).abs.const_mul (2 / l))
    simpa using this
  have hl2 : 0 < 2 / l := by positivity
  have b₀ : ∀ n, ε (s n) ≤ σ n := fun n => by
    simp only [hσd]
    linarith [le_abs_self (ε (s n)), abs_nonneg (σ₁ (s₂ (s₃ (s₄ n)))),
      abs_nonneg (σ₂ (s₃ (s₄ n))), mul_nonneg hl2.le (abs_nonneg (σ₃ (s₄ n)))]
  have b₁ : ∀ n, σ₁ (s₂ (s₃ (s₄ n))) ≤ σ n := fun n => by
    simp only [hσd]
    linarith [le_abs_self (σ₁ (s₂ (s₃ (s₄ n)))), abs_nonneg (ε (s n)),
      abs_nonneg (σ₂ (s₃ (s₄ n))), mul_nonneg hl2.le (abs_nonneg (σ₃ (s₄ n)))]
  have b₂ : ∀ n, σ₂ (s₃ (s₄ n)) ≤ σ n := fun n => by
    simp only [hσd]
    linarith [le_abs_self (σ₂ (s₃ (s₄ n))), abs_nonneg (ε (s n)),
      abs_nonneg (σ₁ (s₂ (s₃ (s₄ n)))), mul_nonneg hl2.le (abs_nonneg (σ₃ (s₄ n)))]
  have b₃ : ∀ n x, Rq P l (few_f P (Q (s n)) l) x ≤ σ n := fun n x => by
    have h := hz₃ (s₄ n) x
    rw [hRc, hy₃0, sub_zero, Complex.norm_real] at h
    have h := mul_le_mul_of_nonneg_left (((le_abs_self _).trans h).trans (le_abs_self _)) hl2.le
    rw [← mul_assoc, show 2 / l * (l / 2) = 1 by field_simp, one_mul] at h
    refine h.trans ?_
    simp only [hσd]
    linarith [abs_nonneg (ε (s n)), abs_nonneg (σ₁ (s₂ (s₃ (s₄ n)))),
      abs_nonneg (σ₂ (s₃ (s₄ n)))]
  have hne : ∀ (u : ℕ → ℂ) (z : ℂ), (∀ n, δ ≤ ‖u n‖) →
      Tendsto (fun n => u (s n)) atTop (𝓝 z) → z ≠ 0 := fun u z h h' =>
    norm_pos_iff.1 (hδ.trans_le (ge_of_tendsto h'.norm (Eventually.of_forall fun n => h _)))
  have hK₁ := hne _ _ hk₁ hK.fst_nhds
  have hK₂ := hne _ _ hk₂ hK.snd_nhds.fst_nhds
  obtain ⟨e₁, e₂, e₃⟩ := few_abs0 hP (fun n => hQ (s n)) (fun n => hle (s n)) hl
    (fun n => hm₁ (s n)) (fun n => hm₂ (s n)) (fun n => hb₁ (s n)) (fun n => hb₂ (s n))
    hK.fst_nhds hK.snd_nhds.fst_nhds hK.snd_nhds.snd_nhds hσ
    (fun n x => (h₁ (s n) x).trans (b₀ n)) (fun n x => (h₂ (s n) x).trans (b₀ n))
    y₁.continuous.measurable y₂.continuous.measurable
    (fun n x => (hz₁ _ x).trans (b₁ n)) (fun n x => (hz₂ _ x).trans (b₂ n)) b₃
    (fun n => h4 (s n)) hK₁ hK₂
  have i₁ : Integrable y₁ μ := y₁.integrable μ
  have i₂ : Integrable y₂ μ := y₂.integrable μ
  by_cases h0 : ∫ y, y₁ y ∂μ = 0
  · have := hno y₁ _ hK₁ h0 e₁
    simpa using (e₃ 1 0 (by simp [this])).1
  set c := (∫ y, y₂ y ∂μ) / ∫ y, y₁ y ∂μ with hc
  set v : S →ᵇ ℂ := y₂ - c • y₁ with hv
  have hvx : ∀ x, v x = y₂ x - c * y₁ x := fun x => by simp [hv]
  have hv0 : ∫ y, v y ∂μ = 0 := by
    simp only [hvx]
    rw [integral_sub i₂ (i₁.const_mul c), integral_const_mul, hc, div_mul_cancel₀ _ h0, sub_self]
  have hRv : ∀ x, Rq P l v x = K.2.1 * v x + (K.2.2 + c * K.2.1 - c * K.1) * y₁ x := by
    intro x
    have := few_Rlin hP hl y₂.continuous.measurable y₁.continuous.measurable
      y₂.norm_coe_le_norm y₁.norm_coe_le_norm 1 (-c) x
    rw [e₁, e₂] at this
    have e : (v : S → ℂ) = fun y => 1 * y₂ y + -c * y₁ y := by
      ext y; rw [hvx]; ring
    rw [e, this]
    ring
  have h5 := hρ v
  simp only [hRv, hv0, mul_zero] at h5
  rw [integral_add ((v.integrable μ).const_mul _) (i₁.const_mul _), integral_const_mul,
    integral_const_mul, hv0, mul_zero, zero_add] at h5
  have h6 := (mul_eq_zero.1 h5).resolve_right h0
  have h7 := hno v _ hK₂ hv0 fun x => by rw [hRv, h6, zero_mul, add_zero]
  have h8 := (e₃ (-c) 1 fun x => by
    have : v x = 0 := by rw [h7]; rfl
    rw [hvx] at this
    linear_combination this).2
  exact one_ne_zero h8

end

section

/-! Linear algebra: two large eigenvalues give two independent almost eigenvectors. -/

private theorem few_eigvec {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℂ) {k : ℂ}
    (hk : k ∈ N.charpoly.roots) : ∃ u : ι → ℂ, u ≠ 0 ∧ N.mulVec u = k • u := by
  rw [← Matrix.charpoly_toLin'] at hk
  have := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (Polynomial.isRoot_of_mem_roots hk)
  obtain ⟨u, hu⟩ := this.exists_hasEigenvector
  exact ⟨u, hu.2, by simpa using hu.apply_eq_smul⟩

/-- Two eigenvalues, counted with multiplicity, give a triangular pair. -/
private theorem few_lin {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℂ) {δ : ℝ}
    (h : ¬ (N.charpoly.roots.filter fun κ => δ < ‖κ‖).card ≤ 1) :
    ∃ (u₁ u₂ : ι → ℂ) (k₁ k₂ β : ℂ), N.mulVec u₁ = k₁ • u₁ ∧
      N.mulVec u₂ = k₂ • u₂ + β • u₁ ∧ δ < ‖k₁‖ ∧ δ < ‖k₂‖ ∧
      ∀ a b : ℂ, a • u₁ + b • u₂ = 0 → a = 0 ∧ b = 0 := by
  obtain ⟨k₁, k₂, t, ht⟩ : ∃ k₁ k₂ t, (N.charpoly.roots.filter fun κ => δ < ‖κ‖) =
      k₁ ::ₘ k₂ ::ₘ t := by
    obtain ⟨k₁, h1⟩ := Multiset.card_pos_iff_exists_mem.1 (Nat.zero_lt_of_lt (not_le.1 h))
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h1
    rw [hs, Multiset.card_cons] at h
    obtain ⟨k₂, h2⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < s.card)
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem h2
    exact ⟨k₁, k₂, t, by rw [hs, ht]⟩
  have m₁ : k₁ ∈ N.charpoly.roots.filter fun κ => δ < ‖κ‖ := by simp [ht]
  have m₂ : k₂ ∈ N.charpoly.roots.filter fun κ => δ < ‖κ‖ := by simp [ht]
  rw [Multiset.mem_filter] at m₁ m₂
  by_cases hk : k₁ = k₂
  · subst hk
    have hc : 2 ≤ N.charpoly.rootMultiplicity k₁ := by
      rw [← Polynomial.count_roots]
      calc 2 ≤ (k₁ ::ₘ k₁ ::ₘ t).count k₁ := by simp
        _ ≤ _ := ht ▸ Multiset.count_le_of_le _ (Multiset.filter_le _ _)
    rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq] at hc
    set f : Module.End ℂ (ι → ℂ) := Matrix.toLin' N with hf
    set W := f.maxGenEigenspace k₁
    by_cases hW : ∀ u ∈ W, f u = k₁ • u
    · obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.1
        ((Nat.succ_pos 1).trans_le hc)
      obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℂ) hc hx
      refine ⟨x, y, k₁, k₁, 0, by simpa [hf] using hW x x.2, by simpa [hf] using hW y y.2,
        m₁.2, m₁.2, fun a b hab => LinearIndependent.pair_iff.1 hy a b (Subtype.ext hab)⟩
    · push Not at hW
      obtain ⟨u, hu, hfu⟩ := hW
      obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hu
      classical
      have hex : ∃ n : ℕ, ((f - k₁ • 1) ^ n) u = 0 := ⟨n, hn⟩
      set g := f - k₁ • (1 : Module.End ℂ (ι → ℂ)) with hg
      obtain ⟨n, hn, hmin⟩ : ∃ n, (g ^ (n + 2)) u = 0 ∧ (g ^ (n + 1)) u ≠ 0 := by
        have h0 := Nat.find_spec hex
        have h1 : Nat.find hex ≠ 0 := fun h => by
          rw [h] at h0
          simp only [pow_zero, one_apply_eq_self] at h0
          exact hfu (by simp [h0])
        have h2 : Nat.find hex ≠ 1 := fun h => by
          rw [h, pow_one] at h0
          exact hfu (by simpa [hg, sub_eq_zero] using h0)
        obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 2 := ⟨Nat.find hex - 2, by omega⟩
        exact ⟨m, hm ▸ h0, Nat.find_min hex (by omega)⟩
      have e : ∀ v, N.mulVec v = k₁ • v + g v := fun v => by simp [hg, hf]
      have e1 : g ((g ^ n) u) = (g ^ (n + 1)) u := by rw [pow_succ']; rfl
      have e2 : g ((g ^ (n + 1)) u) = 0 := by rw [← hn, pow_succ' g (n + 1)]; rfl
      refine ⟨(g ^ (n + 1)) u, (g ^ n) u, k₁, k₁, 1, by rw [e, e2, add_zero],
        by rw [e, e1, one_smul], m₁.2, m₁.2, fun a b hab => ?_⟩
      have hb : b = 0 := by
        have := congrArg g hab
        rw [map_add, map_smul, map_smul, e2, e1, smul_zero, zero_add, map_zero] at this
        exact (smul_eq_zero.1 this).resolve_right hmin
      rw [hb, zero_smul, add_zero] at hab
      exact ⟨(smul_eq_zero.1 hab).resolve_right hmin, hb⟩
  · obtain ⟨u₁, h₁, e₁⟩ := few_eigvec N m₁.1
    obtain ⟨u₂, h₂, e₂⟩ := few_eigvec N m₂.1
    refine ⟨u₁, u₂, k₁, k₂, 0, e₁, by simpa using e₂, m₁.2, m₂.2, fun a b hab => ?_⟩
    have h3 := congrArg N.mulVec hab
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, e₁, e₂, Matrix.mulVec_zero]
      at h3
    have h4 : (b * (k₂ - k₁)) • u₂ = 0 := by
      have := congrArg (k₁ • ·) hab
      simp only [smul_add, smul_zero] at this
      rw [mul_sub, sub_smul, ← sub_self (0 : ι → ℂ)]
      nth_rw 1 [← h3]
      rw [← this]
      module
    have hb : b = 0 := by
      have := (smul_eq_zero.1 h4).resolve_right h₂
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (Ne.symm hk))
    rw [hb, zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.1 hab).resolve_right h₁, hb⟩

/-- A bounded nonzero function can be normalised. -/
private theorem few_norm1 {X : Type*} {w : X → ℂ} {M : ℝ} (hM : ∀ x, ‖w x‖ ≤ M)
    (h0 : ∃ x, w x ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ (∀ x, ‖a * w x‖ ≤ 1) ∧
      ∀ (b : ℂ) (s : ℝ), (∀ x, ‖b * (a * w x)‖ ≤ s) → ‖b‖ ≤ s := by
  let v : lp (fun _ : X => ℂ) ⊤ := ⟨w, memℓp_infty ⟨M, by rintro _ ⟨x, rfl⟩; exact hM x⟩⟩
  obtain ⟨x₀, hx₀⟩ := h0
  have hv : v ≠ 0 := fun h => hx₀ (congrFun (congrArg Subtype.val h) x₀)
  have hv' := norm_pos_iff.2 hv
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ), by simpa using hv, fun x => ?_, fun b s hs => ?_⟩
  · have : ‖w x‖ ≤ ‖v‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero v x
    rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_le_iff₀ hv', mul_one]
    exact this
  · have : ‖(b * ((‖v‖⁻¹ : ℝ) : ℂ)) • v‖ ≤ s :=
      lp.norm_le_of_forall_le ((norm_nonneg _).trans (hs x₀)) fun x => by
        simpa [v, mul_assoc] using hs x
    rwa [norm_smul, norm_mul, Complex.norm_real, norm_inv, norm_norm, mul_assoc,
      inv_mul_cancel₀ hv'.ne', mul_one] at this

/-- Two independent bounded functions can be normalised by a triangular change of basis. -/
private theorem few_norm {X : Type*} {w₁ w₂ : X → ℂ} {M : ℝ} (h₁ : ∀ x, ‖w₁ x‖ ≤ M)
    (h₂ : ∀ x, ‖w₂ x‖ ≤ M)
    (hi : ∀ a b : ℂ, (∀ x, a * w₁ x + b * w₂ x = 0) → a = 0 ∧ b = 0) :
    ∃ a₁ a₂ c : ℂ, a₁ ≠ 0 ∧ (∀ x, ‖a₁ * w₁ x‖ ≤ 1) ∧ (∀ x, ‖a₂ * w₂ x + c * w₁ x‖ ≤ 1) ∧
      ∀ (a b : ℂ) (s : ℝ), (∀ x, ‖a * (a₁ * w₁ x) + b * (a₂ * w₂ x + c * w₁ x)‖ ≤ s) →
        ‖a‖ ≤ 3 * s ∧ ‖b‖ ≤ 3 * s := by
  have h0 : ∃ x, w₁ x ≠ 0 := by
    by_contra! h
    exact one_ne_zero (hi 1 0 fun x => by simp [h]).1
  obtain ⟨a₁, ha₁, hb₁, hc₁⟩ := few_norm1 h₁ h0
  obtain ⟨x₀, -⟩ := h0
  let V := lp (fun _ : X => ℂ) ⊤
  let v₁ : V := ⟨w₁, memℓp_infty ⟨M, by rintro _ ⟨x, rfl⟩; exact h₁ x⟩⟩
  let v₂ : V := ⟨w₂, memℓp_infty ⟨M, by rintro _ ⟨x, rfl⟩; exact h₂ x⟩⟩
  let F := Submodule.span ℂ {v₁}
  have hF : IsClosed (F : Set V) := F.isClosed_of_finiteDimensional
  have hn : v₂ ∉ (F : Set V) := fun h => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    refine one_ne_zero (hi (-c) 1 fun x => ?_).2
    have : c * w₁ x = w₂ x := congrFun (congrArg Subtype.val hc) x
    linear_combination -this
  have hpos := (hF.notMem_iff_infDist_pos ⟨0, F.zero_mem⟩).1 hn
  set ρ := Metric.infDist v₂ F with hρ
  obtain ⟨y, hy, hy2⟩ := (Metric.infDist_lt_iff (r := 2 * ρ) ⟨0, F.zero_mem⟩).1 (by linarith)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hr : ((ρ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hbd : ∀ x, ‖((1 / (2 * ρ) : ℝ) : ℂ) * w₂ x + -((1 / (2 * ρ) : ℝ) : ℂ) * c * w₁ x‖ ≤ 1 := by
    intro x
    have : ‖w₂ x - c * w₁ x‖ ≤ ‖v₂ - c • v₁‖ :=
      lp.norm_apply_le_norm ENNReal.top_ne_zero (v₂ - c • v₁) x
    rw [dist_eq_norm] at hy2
    rw [show ((1 / (2 * ρ) : ℝ) : ℂ) * w₂ x + -((1 / (2 * ρ) : ℝ) : ℂ) * c * w₁ x =
      ((1 / (2 * ρ) : ℝ) : ℂ) * (w₂ x - c * w₁ x) by ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), one_div, inv_mul_le_iff₀ (by positivity)]
    linarith
  refine ⟨a₁, ((1 / (2 * ρ) : ℝ) : ℂ), -((1 / (2 * ρ) : ℝ) : ℂ) * c, ha₁, hb₁, hbd,
    fun a b s hs => ?_⟩
  have hs0 := (norm_nonneg _).trans (hs x₀)
  have hb : ‖b‖ ≤ 2 * s := by
    by_cases hb0 : b = 0
    · simpa [hb0] using hs0
    have h1 : ‖(b * ((1 / (2 * ρ) : ℝ) : ℂ)) • (v₂ - (c - a * a₁ * (2 * ρ) / b) • v₁)‖ ≤ s :=
      lp.norm_le_of_forall_le hs0 fun x => by
        refine le_trans (le_of_eq ?_) (hs x)
        congr 1
        change b * ((1 / (2 * ρ) : ℝ) : ℂ) * (w₂ x - (c - a * a₁ * (2 * ρ) / b) * w₁ x) = _
        push_cast
        field_simp
        ring
    have h2 := Metric.infDist_le_dist_of_mem (x := v₂)
      (F.smul_mem (c - a * a₁ * (2 * ρ) / b) (Submodule.mem_span_singleton_self v₁))
    rw [dist_eq_norm, ← hρ] at h2
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
    have h3 := (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ‖b‖ * (1 / (2 * ρ)))).trans h1
    have h4 : ‖b‖ * (1 / (2 * ρ)) * ρ = ‖b‖ / 2 := by field_simp
    linarith
  refine ⟨?_, by linarith⟩
  have := hc₁ a (s + 2 * s) fun x => ?_
  · linarith
  · have h5 := norm_sub_le (a * (a₁ * w₁ x) + b * (((1 / (2 * ρ) : ℝ) : ℂ) * w₂ x +
      -((1 / (2 * ρ) : ℝ) : ℂ) * c * w₁ x)) (b * (((1 / (2 * ρ) : ℝ) : ℂ) * w₂ x +
      -((1 / (2 * ρ) : ℝ) : ℂ) * c * w₁ x))
    rw [add_sub_cancel_right] at h5
    refine h5.trans (add_le_add (hs x) ?_)
    rw [norm_mul]
    nlinarith [hbd x, norm_nonneg b]

end

section

/-! The discretised resolvent of a box is uniformly close to the resolvent. -/

variable {d : ℕ} {c : E d → E d} {p : ℝ → E d → Measure (E d)}
  {q : E d → E d → ℝ → E d → Measure (E d)}

private theorem few_lo (n : ℕ) (i : Fin d) : 0 < lo d n i := by unfold lo; positivity

private theorem few_lohi {n : ℕ} (hn : 1 ≤ n) (i : Fin d) : lo d n i < hi d n i := by
  unfold lo hi
  calc (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    _ < 2 ^ n := one_lt_pow₀ (by norm_num) (by omega)

private theorem few_Kq (K : KD d c p q) (n : ℕ) : few_K (q (lo d n) (hi d n)) :=
  ⟨K.q_meas _ _, fun t x => (K.q_le _ _ (few_lo n) t x univ).trans (K.p_le t x)⟩

/-- Uniform modulus of continuity of the resolvent of a box. -/
private theorem few_mod (K : KD d c p q) {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl : 0 < l) {ε : ℝ}
    (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∀ w : E d → ℂ, Measurable w → (∀ x, ‖w x‖ ≤ 1) →
      ∀ x ∈ box (lo d n) (hi d n), ∀ x' ∈ box (lo d n) (hi d n), ‖x - x'‖ ≤ η →
        ‖Rq (q (lo d n) (hi d n)) l w x - Rq (q (lo d n) (hi d n)) l w x'‖ ≤ ε := by
  obtain ⟨C, hC, h⟩ := q_lip K (few_lo n) (few_lohi hn)
  have hQ := few_Kq K n
  set Q := q (lo d n) (hi d n)
  set r : ℝ := min 1 (ε / (6 + 4 * C / l)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := min_le_left _ _
  have hr2 : r * (6 + 4 * C / l) ≤ ε := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  have hs : √(r ^ 2) = r := Real.sqrt_sq hr0.le
  refine ⟨r ^ 2, by positivity, fun w hw hb x hx x' hx' hxx => ?_⟩
  have hi := fun x => few_Rint hQ hl hw.stronglyMeasurable hb x
  have hA : ∀ t, r ^ 2 ≤ t → ‖(∫ y, w y ∂Q t x) - ∫ y, w y ∂Q t x'‖ ≤ 4 * C * r := by
    intro t ht
    have h1 : C * (√(r ^ 2) + ‖x - x'‖ / √(r ^ 2)) ≤ 2 * C * r := by
      rw [hs]
      have : ‖x - x'‖ / r ≤ r := by rw [div_le_iff₀ hr0]; nlinarith
      nlinarith
    have h2 := fun g hg hb => (h (r ^ 2) ⟨by positivity, by nlinarith⟩ t ht x hx x' hx' g hg
      hb).trans h1
    have i := fun x => few_int hQ hw.stronglyMeasurable hb t x
    have h3 := h2 (fun y => (w y).re) (Complex.measurable_re.comp hw)
      fun y => (Complex.abs_re_le_norm _).trans (hb y)
    have h4 := h2 (fun y => (w y).im) (Complex.measurable_im.comp hw)
      fun y => (Complex.abs_im_le_norm _).trans (hb y)
    have e1 : ∀ x, ∫ y, (w y).re ∂Q t x = (∫ y, w y ∂Q t x).re := fun x => integral_re (i x)
    have e2 : ∀ x, ∫ y, (w y).im ∂Q t x = (∫ y, w y ∂Q t x).im := fun x => integral_im (i x)
    rw [e1, e1, ← Complex.sub_re] at h3
    rw [e2, e2, ← Complex.sub_im] at h4
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  have hr3 : 0 < 1 / r ^ 2 := by positivity
  unfold Rq
  rw [← integral_sub (hi x) (hi x')]
  refine (norm_integral_le_of_norm_le (((few_exp hr3).1.const_mul 6).add
    ((few_exp hl).1.mul_const (4 * C * r))) ((ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ fun t ht => ?_))).trans ?_
  · have ht : 0 < t := ht
    have p1 := Real.exp_pos (-(1 / r ^ 2) * t)
    have p2 : Real.exp (-l * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
    rcases le_or_gt (r ^ 2) t with h1 | h1
    · have := mul_le_mul_of_nonneg_left (hA t h1) (Real.exp_pos (-l * t)).le
      linarith
    · have h2 : ‖(∫ y, w y ∂Q t x) - ∫ y, w y ∂Q t x'‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by
          linarith [few_bd hQ zero_le_one hb t x, few_bd hQ zero_le_one hb t x'])
      have h3 : Real.exp (-1) ≤ Real.exp (-(1 / r ^ 2) * t) := by
        refine Real.exp_le_exp.2 ?_
        have : 1 / r ^ 2 * t ≤ 1 := by
          rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith
        linarith
      have h4 : 1 / 3 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) Real.exp_one_lt_three.le
      have h5 : Real.exp (-l * t) * ‖(∫ y, w y ∂Q t x) - ∫ y, w y ∂Q t x'‖ ≤ 1 * 2 := by
        gcongr
      have h6 : 0 ≤ Real.exp (-l * t) * (4 * C * r) := by positivity
      linarith
  · rw [integral_add' ((few_exp hr3).1.const_mul 6) ((few_exp hl).1.mul_const _),
      integral_const_mul, integral_mul_const, (few_exp hr3).2, (few_exp hl).2, one_div_one_div]
    refine le_trans ?_ hr2
    have : r ^ 2 ≤ r := by nlinarith
    calc 6 * r ^ 2 + 1 / l * (4 * C * r) ≤ 6 * r + 1 / l * (4 * C * r) := by linarith
      _ = _ := by ring

/-- The step function `exp Θ * u` on the `n`-th box. -/
private def few_W (Θ : E d → ℝ) (n m : ℕ) (u : (Fin d → Fin (4 ^ m)) → ℂ) (x : E d) : ℂ :=
  ∑ J, u J * (((cube m J ∩ box (lo d n) (hi d n)).indicator (fun y => Real.exp (Θ y)) x : ℝ) : ℂ)

private theorem few_W_out (Θ : E d → ℝ) {n m : ℕ} (u : (Fin d → Fin (4 ^ m)) → ℂ) {x : E d}
    (hx : x ∉ box (lo d n) (hi d n)) : few_W Θ n m u x = 0 :=
  Finset.sum_eq_zero fun J _ => by
    rw [indicator_of_notMem fun h => hx (inter_subset_right h)]; simp

private theorem few_cube_uniq {m : ℕ} {I J : Fin d → Fin (4 ^ m)} {x : E d} (h : x ∈ cube m I)
    (h' : x ∈ cube m J) : I = J := by
  ext i
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have a := (h i).1.trans_lt (h' i).2
  have b := (h' i).1.trans_lt (h i).2
  rw [div_lt_div_iff_of_pos_right h2] at a b
  norm_cast at a b
  omega

private theorem few_W_in (Θ : E d → ℝ) {n m : ℕ} (u : (Fin d → Fin (4 ^ m)) → ℂ) {x : E d}
    {I : Fin d → Fin (4 ^ m)} (hx : x ∈ cube m I ∩ box (lo d n) (hi d n)) :
    few_W Θ n m u x = u I * Real.exp (Θ x) := by
  unfold few_W
  rw [Finset.sum_eq_single I, indicator_of_mem hx]
  · intro J _ hJ
    rw [indicator_of_notMem fun h => hJ (few_cube_uniq (inter_subset_left h) hx.1)]
    simp
  · simp

private theorem few_W_lin (Θ : E d → ℝ) {n m : ℕ} (u v : (Fin d → Fin (4 ^ m)) → ℂ) (a b : ℂ)
    (x : E d) :
    few_W Θ n m (a • u + b • v) x = a * few_W Θ n m u x + b * few_W Θ n m v x := by
  simp only [few_W, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem few_cube_ex {n m : ℕ} (hnm : n ≤ m) {x : E d} (hx : x ∈ box (lo d n) (hi d n)) :
    ∃ I : Fin d → Fin (4 ^ m), x ∈ cube m I := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have h0 : ∀ i, 0 ≤ x i * 2 ^ m := fun i =>
    mul_nonneg ((few_lo n i).trans (hx i (mem_univ i)).1).le h2.le
  have h1 : ∀ i, ⌊x i * 2 ^ m⌋₊ < 4 ^ m := fun i => by
    rw [Nat.floor_lt (h0 i)]
    have a : x i < 2 ^ n := (hx i (mem_univ i)).2
    have b : (2 : ℝ) ^ n ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hnm
    have e : (((4 ^ m : ℕ)) : ℝ) = 2 ^ m * 2 ^ m := by push_cast; rw [← mul_pow]; norm_num
    rw [e]
    exact mul_lt_mul_of_pos_right (a.trans_le b) h2
  refine ⟨fun i => ⟨_, h1 i⟩, fun i => ⟨?_, ?_⟩⟩
  · rw [div_le_iff₀ h2]; exact Nat.floor_le (h0 i)
  · rw [lt_div_iff₀ h2]; exact Nat.lt_floor_add_one _

private theorem few_cube_meas (m : ℕ) (I : Fin d → Fin (4 ^ m)) : MeasurableSet (cube m I) := by
  have : cube m I = Set.pi univ fun i => Ico (((I i : ℕ) : ℝ) / 2 ^ m)
      ((((I i : ℕ) : ℝ) + 1) / 2 ^ m) := by ext x; simp [cube]
  rw [this]
  exact MeasurableSet.univ_pi fun i => measurableSet_Ico

private theorem few_box_meas (α β : E d) : MeasurableSet (box α β) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

/-- Cubes are aligned with the boxes. -/
private theorem few_vol {n m : ℕ} (hnm : n ≤ m) {I : Fin d → Fin (4 ^ m)} {z : E d}
    (hz : z ∈ cube m I ∩ box (lo d n) (hi d n)) :
    volume (cube m I ∩ box (lo d n) (hi d n)) = ENNReal.ofReal (((2 : ℝ) ^ m) ^ d)⁻¹ := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hv : ∀ i, (((I i : ℕ) : ℝ) + 1) / 2 ^ m - ((I i : ℕ) : ℝ) / 2 ^ m = (2 ^ m)⁻¹ :=
    fun i => by field_simp; ring
  have hp : ENNReal.ofReal (((2 : ℝ) ^ m) ^ d)⁻¹ = ∏ _i : Fin d, ENNReal.ofReal (2 ^ m)⁻¹ := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
    simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  refine le_antisymm ?_ ?_
  · have hs : cube (n + k) I ∩ box (lo d n) (hi d n) ⊆ Set.pi univ fun i =>
        Ico (((I i : ℕ) : ℝ) / 2 ^ (n + k)) ((((I i : ℕ) : ℝ) + 1) / 2 ^ (n + k)) :=
      fun x hx i _ => hx.1 i
    refine (measure_mono hs).trans ?_
    rw [Real.volume_pi_Ico, hp]
    simp [hv]
  · refine le_trans ?_ (measure_mono (s := Set.pi univ fun i =>
      Ioo (((I i : ℕ) : ℝ) / 2 ^ (n + k)) ((((I i : ℕ) : ℝ) + 1) / 2 ^ (n + k)))
      fun x hx => ⟨fun i => ⟨(hx i (mem_univ i)).1.le, (hx i (mem_univ i)).2⟩, fun i _ => ?_⟩)
    · rw [Real.volume_pi_Ioo, hp]
      simp [hv]
    · have a1 := (hz.2 i (mem_univ i)).1.trans (hz.1 i).2
      have a2 := (hz.1 i).1.trans_lt (hz.2 i (mem_univ i)).2
      have b := hx i (mem_univ i)
      simp only [lo, hi] at a1 a2 ⊢
      have e1 : (1 / 2 : ℝ) ^ n = ((2 ^ k : ℕ) : ℝ) / 2 ^ (n + k) := by
        push_cast; rw [pow_add, one_div, inv_pow]; field_simp
      have e2 : (2 : ℝ) ^ n = ((2 ^ (n + (n + k)) : ℕ) : ℝ) / 2 ^ (n + k) := by
        push_cast; rw [pow_add 2 n (n + k)]; field_simp
      rw [e1, div_lt_div_iff_of_pos_right h2] at a1
      rw [e2, div_lt_div_iff_of_pos_right h2] at a2
      norm_cast at a1 a2
      constructor
      · rw [e1]
        refine lt_of_le_of_lt ?_ b.1
        gcongr
        exact_mod_cast Nat.lt_succ_iff.1 a1
      · rw [e2]
        refine lt_of_lt_of_le b.2 ?_
        gcongr
        exact_mod_cast a2

end

section

/-! The discretised resolvent of a box is uniformly close to the resolvent, part two. -/

private theorem few_Rsum {S ι : Type*} [MeasurableSpace S] [Fintype ι] {Q : ℝ → S → Measure S}
    (hQ : few_K Q) {l : ℝ} (hl : 0 < l) (u : ι → ℂ) {g : ι → S → ℝ} (hg : ∀ J, Measurable (g J))
    {M : ℝ} (hM : ∀ J x, ‖g J x‖ ≤ M) (x : S) :
    Rq Q l (fun y => ∑ J, u J * (g J y : ℂ)) x = ∑ J, u J * ((Rq Q l (g J) x : ℝ) : ℂ) := by
  have hm : ∀ J, StronglyMeasurable fun y => (g J y : ℂ) :=
    fun J => (Complex.measurable_ofReal.comp (hg J)).stronglyMeasurable
  have hb : ∀ J x, ‖(g J x : ℂ)‖ ≤ M := fun J x => by rw [Complex.norm_real]; exact hM J x
  simp only [← few_Rof]
  unfold Rq
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun J _ => (few_Rint hQ hl (hm J) (hb J) x).const_mul (u J)]
  congr 1 with t
  rw [integral_finsetSum _ fun J _ => (few_int hQ (hm J) (hb J) t x).const_mul (u J),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [integral_const_mul, Complex.real_smul, Complex.real_smul]
  ring

variable {d : ℕ} {c : E d → E d} {p : ℝ → E d → Measure (E d)}
  {q : E d → E d → ℝ → E d → Measure (E d)} {Θ : E d → ℝ}

private theorem few_Icc (n : ℕ) : Icc (lo d n) (hi d n) ⊆ orthant d :=
  fun _ hx i => (few_lo n i).trans_le (hx.1 i)

private theorem few_boxIcc (n : ℕ) : box (lo d n) (hi d n) ⊆ Icc (lo d n) (hi d n) :=
  fun _ hx => ⟨fun i => (hx i (mem_univ i)).1.le, fun i => (hx i (mem_univ i)).2.le⟩

private theorem few_gm (hΘ : ContinuousOn Θ (orthant d)) (n m : ℕ) (J : Fin d → Fin (4 ^ m)) :
    Measurable ((cube m J ∩ box (lo d n) (hi d n)).indicator fun y => Real.exp (Θ y)) := by
  classical
  rw [← piecewise_eq_indicator]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const
    ((few_cube_meas m J).inter (few_box_meas _ _))
  exact Real.continuous_exp.comp_continuousOn
    (hΘ.mono (inter_subset_right.trans ((few_boxIcc n).trans (few_Icc n))))

private theorem few_gb (hΘ : ContinuousOn Θ (orthant d)) (n : ℕ) : ∃ T : ℝ,
    (∀ x ∈ box (lo d n) (hi d n), |Θ x| ≤ T) ∧ ∀ (m : ℕ) (J : Fin d → Fin (4 ^ m)) (x : E d),
      ‖(cube m J ∩ box (lo d n) (hi d n)).indicator (fun y => Real.exp (Θ y)) x‖ ≤
        Real.exp T := by
  obtain ⟨T, hT⟩ := (isCompact_Icc (a := lo d n) (b := hi d n)).exists_bound_of_continuousOn
    (hΘ.mono (few_Icc n))
  refine ⟨T, fun x hx => hT x (few_boxIcc n hx), fun m J x => ?_⟩
  by_cases hx : x ∈ cube m J ∩ box (lo d n) (hi d n)
  · rw [indicator_of_mem hx, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hT x (few_boxIcc n hx.2)))
  · rw [indicator_of_notMem hx, norm_zero]
    exact (Real.exp_pos _).le

private theorem few_Wm (hΘ : ContinuousOn Θ (orthant d)) (n m : ℕ) (u : (Fin d → Fin (4 ^ m)) → ℂ) :
    Measurable (few_W Θ n m u) :=
  Finset.measurable_sum _ fun J _ =>
    (Complex.measurable_ofReal.comp (few_gm hΘ n m J)).const_mul _

/-- The matrix, acting on complex vectors, in terms of step functions. -/
private theorem few_N (K : KD d c p q) (hΘ : ContinuousOn Θ (orthant d)) {l : ℝ} (hl : 0 < l)
    (n m : ℕ)
    (u : (Fin d → Fin (4 ^ m)) → ℂ) (I : Fin d → Fin (4 ^ m)) :
    ((Mat q Θ l n m).map (algebraMap ℝ ℂ)).mulVec u I = ((((2 : ℝ) ^ m) ^ d : ℝ) : ℂ) *
      ∫ x in cube m I ∩ box (lo d n) (hi d n), ((Real.exp (-Θ x) : ℝ) : ℂ) *
        Rq (q (lo d n) (hi d n)) l (few_W Θ n m u) x := by
  have hQ := few_Kq K n
  obtain ⟨T, hT, hb⟩ := few_gb hΘ n
  have hm := few_gm hΘ n m
  have hA : MeasurableSet (cube m I ∩ box (lo d n) (hi d n)) :=
    (few_cube_meas m I).inter (few_box_meas _ _)
  have hv : volume (cube m I ∩ box (lo d n) (hi d n)) ≠ ⊤ :=
    measure_ne_top_of_subset (inter_subset_right.trans (few_boxIcc n)) isCompact_Icc.measure_ne_top
  have hin : ∀ J, IntegrableOn (fun x => Real.exp (-Θ x) * Rq (q (lo d n) (hi d n)) l
      ((cube m J ∩ box (lo d n) (hi d n)).indicator fun y => Real.exp (Θ y)) x)
      (cube m I ∩ box (lo d n) (hi d n)) := fun J => by
    refine IntegrableOn.of_bound (C := Real.exp T * (Real.exp T / l)) hv.lt_top ?_ ?_
    · refine AEStronglyMeasurable.mul ?_
        (few_Rsm hQ l (hm J).stronglyMeasurable).aestronglyMeasurable
      exact (Real.continuous_exp.comp_continuousOn ((hΘ.mono (inter_subset_right.trans
        ((few_boxIcc n).trans (few_Icc n)))).neg)).aestronglyMeasurable hA
    · refine (ae_restrict_iff' hA).2 (ae_of_all _ fun x hx => ?_)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul (Real.exp_le_exp.2 ?_) (few_Rbd hQ hl (hb m J) x) (norm_nonneg _)
        (Real.exp_pos _).le
      exact (neg_le_abs _).trans (hT x hx.2)
  have e : ∀ x, ((Real.exp (-Θ x) : ℝ) : ℂ) * Rq (q (lo d n) (hi d n)) l (few_W Θ n m u) x =
      ∑ J, u J * ((Real.exp (-Θ x) * Rq (q (lo d n) (hi d n)) l
        ((cube m J ∩ box (lo d n) (hi d n)).indicator fun y => Real.exp (Θ y)) x : ℝ) : ℂ) := by
    intro x
    rw [show Rq (q (lo d n) (hi d n)) l (few_W Θ n m u) x = _ from
      few_Rsum hQ hl u hm (hb m) x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    push_cast
    ring
  have hc : ∀ J, IntegrableOn (fun x => u J * ((Real.exp (-Θ x) * Rq (q (lo d n) (hi d n)) l
      ((cube m J ∩ box (lo d n) (hi d n)).indicator fun y => Real.exp (Θ y)) x : ℝ) : ℂ))
      (cube m I ∩ box (lo d n) (hi d n)) := fun J => (hin J).ofReal.const_mul (u J)
  simp only [e]
  rw [integral_finsetSum _ fun J _ => hc J, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  change ((Mat q Θ l n m I J : ℝ) : ℂ) * u J = _
  rw [integral_const_mul, integral_complex_ofReal, Mat, Complex.ofReal_mul]
  ring

/-- Discretisation error. -/
private theorem few_disc (K : KD d c p q) (hΘ : ContinuousOn Θ (orthant d)) {l : ℝ} (hl : 0 < l)
    {n : ℕ}
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
      ∀ u : (Fin d → Fin (4 ^ m)) → ℂ, (∀ x, ‖few_W Θ n m u x‖ ≤ 1) → ∀ x,
        ‖Rq (q (lo d n) (hi d n)) l (few_W Θ n m u) x -
          few_W Θ n m (((Mat q Θ l n m).map (algebraMap ℝ ℂ)).mulVec u) x‖ ≤ ε := by
  obtain ⟨η₁, h₁, hη₁⟩ := few_mod K hn hl (half_pos hε)
  obtain ⟨η₂, h₂, hη₂⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := lo d n) (b := hi d n)).uniformContinuousOn_of_continuous
      (hΘ.mono (few_Icc n))) (min 1 (ε * l / 4)) (by positivity)
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (lt_min h₁ h₂) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨max n m₀, fun m hm u hu x => ?_⟩
  have hQ := few_Kq K n
  by_cases hx : x ∈ box (lo d n) (hi d n)
  swap
  · have : Rq (q (lo d n) (hi d n)) l (few_W Θ n m u) x = 0 := by
      simp [Rq, K.q_out _ _ _ x hx]
    rw [this, few_W_out Θ _ hx, sub_zero, norm_zero]
    exact hε.le
  obtain ⟨I, hI⟩ := few_cube_ex ((le_max_left _ _).trans hm) hx
  have hxA : x ∈ cube m I ∩ box (lo d n) (hi d n) := ⟨hI, hx⟩
  have hvol := few_vol ((le_max_left _ _).trans hm) hxA
  have hA : MeasurableSet (cube m I ∩ box (lo d n) (hi d n)) :=
    (few_cube_meas m I).inter (few_box_meas _ _)
  have hWm := few_Wm hΘ n m u
  have hRm := few_Rsm hQ l hWm.stronglyMeasurable
  have hRb := few_Rbd hQ hl hu
  rw [few_W_in Θ _ hxA, few_N K hΘ hl]
  set R := Rq (q (lo d n) (hi d n)) l (few_W Θ n m u) with hR
  set A := cube m I ∩ box (lo d n) (hi d n) with hAdef
  set V : ℝ := ((2 : ℝ) ^ m) ^ d with hV
  have hV0 : 0 < V := by positivity
  have hvr : volume.real A = V⁻¹ := by
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity)]
  have hfin : volume A ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  have key : ∀ y ∈ A, ‖R x - ((Real.exp (Θ x) : ℝ) : ℂ) * (((Real.exp (-Θ y) : ℝ) : ℂ) * R y)‖ ≤
      ε := by
    intro y hy
    have hdist : ‖x - y‖ ≤ (1 / 2) ^ m₀ := by
      refine le_trans ?_ (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        ((le_max_right _ _).trans hm))
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      have a := hxA.1 i
      have b := hy.1 i
      have e : (((I i : ℕ) : ℝ) + 1) / 2 ^ m = ((I i : ℕ) : ℝ) / 2 ^ m + (1 / 2) ^ m := by
        rw [add_div, one_div_pow]
      rw [e] at a b
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    have hd := hdist.trans_lt hm₀
    have a1 := hη₁ _ hWm hu x hx y hy.2 (hd.le.trans (min_le_left _ _))
    have a2 := hη₂ x (few_boxIcc n hx) y (few_boxIcc n hy.2)
      (by rw [dist_eq_norm]; exact hd.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at a2
    have a3 := Real.abs_exp_sub_one_le (a2.le.trans (min_le_left _ _))
    have a4 := a2.le.trans (min_le_right _ _)
    have e : R x - ((Real.exp (Θ x) : ℝ) : ℂ) * (((Real.exp (-Θ y) : ℝ) : ℂ) * R y) =
        (R x - R y) - ((Real.exp (Θ x - Θ y) - 1 : ℝ) : ℂ) * R y := by
      rw [sub_eq_add_neg (Θ x), Real.exp_add]
      push_cast
      ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have a5 : |Real.exp (Θ x - Θ y) - 1| * ‖R y‖ ≤ ε * l / 2 * (1 / l) :=
      mul_le_mul (by linarith) (hRb y) (norm_nonneg _) (by positivity)
    have : ε * l / 2 * (1 / l) = ε / 2 := by field_simp
    linarith
  have hi : IntegrableOn (fun y => ((Real.exp (Θ x) : ℝ) : ℂ) *
      (((Real.exp (-Θ y) : ℝ) : ℂ) * R y)) A := by
    refine IntegrableOn.of_bound (C := ε + 1 / l) hfin.lt_top ?_
      ((ae_restrict_iff' hA).2 (ae_of_all _ fun y hy => ?_))
    · refine (AEStronglyMeasurable.mul ?_ hRm.aestronglyMeasurable).const_mul _
      exact (Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn
        ((hΘ.mono (inter_subset_right.trans ((few_boxIcc n).trans
          (few_Icc n)))).neg))).aestronglyMeasurable hA
    · have := (norm_sub_rev _ _).le.trans (key y hy)
      have h2 := norm_le_norm_add_norm_sub' (((Real.exp (Θ x) : ℝ) : ℂ) *
        (((Real.exp (-Θ y) : ℝ) : ℂ) * R y)) (R x)
      linarith [hRb x]
  have e : R x - ((V : ℝ) : ℂ) * (∫ y in A, ((Real.exp (-Θ y) : ℝ) : ℂ) * R y) *
      ((Real.exp (Θ x) : ℝ) : ℂ) = ((V : ℝ) : ℂ) * ∫ y in A, (R x -
        ((Real.exp (Θ x) : ℝ) : ℂ) * (((Real.exp (-Θ y) : ℝ) : ℂ) * R y)) := by
    rw [integral_sub (integrableOn_const hfin) hi, integral_const_mul, setIntegral_const, hvr,
      Complex.real_smul]
    have : (V : ℂ) ≠ 0 := by exact_mod_cast hV0.ne'
    push_cast
    field_simp
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hV0.le]
  have h := norm_setIntegral_le_of_norm_le_const hfin.lt_top key
  rw [hvr] at h
  calc _ ≤ V * (ε * V⁻¹) := by gcongr
    _ = ε := by field_simp

end

section

/-! Large eigenvalues of the discretised resolvents, and `few_eigs`. -/

variable {d : ℕ} {c : E d → E d} {p : ℝ → E d → Measure (E d)}
  {q : E d → E d → ℝ → E d → Measure (E d)} {Θ : E d → ℝ}

private theorem few_Wb (hΘ : ContinuousOn Θ (orthant d)) (n m : ℕ) (u : (Fin d → Fin (4 ^ m)) → ℂ) :
    ∃ M : ℝ, ∀ x, ‖few_W Θ n m u x‖ ≤ M := by
  obtain ⟨T, -, hb⟩ := few_gb hΘ n
  refine ⟨∑ J, ‖u J‖ * Real.exp T, fun x => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun J _ => ?_)⟩
  rw [norm_mul, Complex.norm_real]
  gcongr
  exact hb m J x

/-- A pair of almost invariant functions on the `n`-th box. -/
private def few_P (Q : ℝ → E d → Measure (E d)) (D : Set (E d)) (l ε δ : ℝ) : Prop :=
  ∃ (w₁ w₂ : E d → ℂ) (k₁ k₂ β : ℂ), Measurable w₁ ∧ Measurable w₂ ∧ (∀ x, ‖w₁ x‖ ≤ 1) ∧
    (∀ x, ‖w₂ x‖ ≤ 1) ∧ (∀ x, x ∉ D → w₁ x = 0 ∧ w₂ x = 0) ∧ δ < ‖k₁‖ ∧ δ < ‖k₂‖ ∧
    (∀ x, ‖Rq Q l w₁ x - k₁ * w₁ x‖ ≤ ε) ∧
    (∀ x, ‖Rq Q l w₂ x - (k₂ * w₂ x + β * w₁ x)‖ ≤ ε) ∧
    ∀ (a b : ℂ) (s : ℝ), (∀ x, ‖a * w₁ x + b * w₂ x‖ ≤ s) → ‖a‖ ≤ 3 * s ∧ ‖b‖ ≤ 3 * s

private theorem few_data (K : KD d c p q) (hΘ : ContinuousOn Θ (orthant d)) {l : ℝ} (hl : 0 < l)
    {n : ℕ}
    (hn : 1 ≤ n) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
      (∀ κ ∈ eigs (Mat q Θ l n m), ‖κ‖ ≤ 1 / l + ε) ∧
      (¬ ((eigs (Mat q Θ l n m)).filter fun κ => δ < ‖κ‖).card ≤ 1 →
        few_P (q (lo d n) (hi d n)) (box (lo d n) (hi d n)) l ε δ) := by
  obtain ⟨m₀, hm₀⟩ := few_disc K hΘ hl hn hε
  have hQ := few_Kq K n
  refine ⟨m₀, fun m hm => ?_⟩
  have hd := hm₀ m hm
  have h0 : ∀ u : (Fin d → Fin (4 ^ m)) → ℂ, (∀ x, few_W Θ n m u x = 0) →
      ((Mat q Θ l n m).map (algebraMap ℝ ℂ)).mulVec u = 0 := fun u hu => by
    ext I
    rw [few_N K hΘ hl, show few_W Θ n m u = fun _ => 0 from funext hu]
    simp [Rq]
  unfold eigs
  set N := (Mat q Θ l n m).map (algebraMap ℝ ℂ)
  constructor
  · intro κ hκ
    obtain ⟨u, hu0, hu⟩ := few_eigvec N hκ
    by_cases hκ0 : κ = 0
    · rw [hκ0, norm_zero]; positivity
    obtain ⟨M, hM⟩ := few_Wb hΘ n m u
    obtain ⟨a, -, ha1, ha2⟩ := few_norm1 hM (by
      by_contra! h
      have := h0 u h
      rw [hu] at this
      exact (smul_ne_zero hκ0 hu0) this)
    have e : ∀ (a : ℂ) x, few_W Θ n m (a • u) x = a * few_W Θ n m u x := fun a x => by
      simpa using few_W_lin Θ u 0 a 0 x
    refine ha2 κ _ fun x => ?_
    have h1 := hd (a • u) (fun x => by rw [e]; exact ha1 x) x
    have h2 := few_Rbd hQ hl (g := few_W Θ n m (a • u)) (M := 1)
      (fun x => by rw [e]; exact ha1 x) x
    rw [Matrix.mulVec_smul, hu, smul_smul, e] at h1
    rw [norm_sub_rev] at h1
    have h3 := norm_le_norm_add_norm_sub' (a * κ * few_W Θ n m u x)
      (Rq (q (lo d n) (hi d n)) l (few_W Θ n m (a • u)) x)
    rw [show κ * (a * few_W Θ n m u x) = a * κ * few_W Θ n m u x by ring]
    linarith
  · intro h
    obtain ⟨u₁, u₂, k₁, k₂, β, e₁, e₂, hk₁, hk₂, hi⟩ := few_lin N h
    obtain ⟨M₁, hM₁⟩ := few_Wb hΘ n m u₁
    obtain ⟨M₂, hM₂⟩ := few_Wb hΘ n m u₂
    have hk0 : k₁ ≠ 0 := norm_pos_iff.1 (hδ.trans hk₁)
    have hk0' : k₂ ≠ 0 := norm_pos_iff.1 (hδ.trans hk₂)
    obtain ⟨a₁, a₂, c, ha₁, hb₁, hb₂, h4⟩ := few_norm (w₁ := few_W Θ n m u₁)
      (w₂ := few_W Θ n m u₂) (M := max M₁ M₂) (fun x => (hM₁ x).trans (le_max_left _ _))
      (fun x => (hM₂ x).trans (le_max_right _ _)) fun a b hab => by
        have h1 := h0 (a • u₁ + b • u₂) fun x => by rw [few_W_lin]; exact hab x
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, e₁, e₂] at h1
        have h2 := hi (a * k₁ + b * β) (b * k₂) (by rw [← h1]; module)
        have hb : b = 0 := (mul_eq_zero.1 h2.2).resolve_right hk0'
        have h3 := h2.1
        rw [hb, zero_mul, add_zero] at h3
        exact ⟨(mul_eq_zero.1 h3).resolve_right hk0, hb⟩
    have w₁ : ∀ x, few_W Θ n m (a₁ • u₁) x = a₁ * few_W Θ n m u₁ x := fun x => by
      simpa using few_W_lin Θ u₁ 0 a₁ 0 x
    have w₂ := few_W_lin (n := n) Θ u₂ u₁ a₂ c
    refine ⟨few_W Θ n m (a₁ • u₁), few_W Θ n m (a₂ • u₂ + c • u₁), k₁, k₂,
      (a₂ * β + c * k₁ - c * k₂) / a₁, few_Wm hΘ n m _, few_Wm hΘ n m _,
      fun x => by rw [w₁]; exact hb₁ x, fun x => by rw [w₂]; exact hb₂ x,
      fun x hx => ⟨few_W_out Θ _ hx, few_W_out Θ _ hx⟩, hk₁, hk₂, fun x => ?_, fun x => ?_,
      fun a b s hs => h4 a b s fun x => by have := hs x; rwa [w₁, w₂] at this⟩
    · have := hd (a₁ • u₁) (fun x => by rw [w₁]; exact hb₁ x) x
      rw [Matrix.mulVec_smul, e₁, smul_comm] at this
      rwa [show few_W Θ n m (k₁ • a₁ • u₁) x = k₁ * few_W Θ n m (a₁ • u₁) x by
        simpa using few_W_lin Θ (a₁ • u₁) 0 k₁ 0 x] at this
    · have := hd (a₂ • u₂ + c • u₁) (fun x => by rw [w₂]; exact hb₂ x) x
      rw [show N.mulVec (a₂ • u₂ + c • u₁) = k₂ • (a₂ • u₂ + c • u₁) +
        ((a₂ * β + c * k₁ - c * k₂) / a₁) • (a₁ • u₁) by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, e₁, e₂, smul_smul _ a₁,
            div_mul_cancel₀ _ ha₁]
          module, few_W_lin] at this
      exact this

/-- The eigenmeasure pairs with the resolvent through a number. -/
private theorem few_rho {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : ℝ → S → Measure S} (hS : SG P) {r : ℝ} {φ : S →ᵇ ℝ} {μ : Measure S}
    (hP : Perron P r φ μ) {l : ℝ} (hl : 0 < l) :
    ∃ ρ : ℂ, ∀ v : S →ᵇ ℂ, ∫ x, Rq P l v x ∂μ = ρ * ∫ x, v x ∂μ := by
  have hK : few_K P := ⟨hS.meas, hS.mass⟩
  have := hP.prob
  refine ⟨((∫ t in Ioi (0 : ℝ), Real.exp (-l * t) * r ^ t : ℝ) : ℂ), fun v => ?_⟩
  have hv : Measurable v := v.continuous.measurable
  rw [few_swap hK hl hv v.norm_coe_le_norm, ← Complex.real_smul, ← integral_smul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have : IsFiniteMeasure (ENNReal.ofReal (r ^ t) • μ) := μ.smul_finite ENNReal.ofReal_ne_top
  rw [← few_bind (m' := ENNReal.ofReal (r ^ t) • μ) (κ := P t) (hS.meas.comp measurable_prodMk_left)
    (hS.mass t) (fun A hA => (hP.left t (le_of_lt ht) A hA).symm) hv v.norm_coe_le_norm,
    integral_smul_measure, ENNReal.toReal_ofReal (Real.rpow_nonneg hP.r_pos.le t), smul_smul]

private theorem few_om (d : ℕ) : IsOpen (orthant d) := by
  have : orthant d = ⋂ i, {z | 0 < z i} := by ext z; simp [orthant]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

private theorem few_pXa (Q : ℝ → E d → Measure (E d)) (t : ℝ) (x : orthant d) {A : Set (orthant d)}
    (hA : MeasurableSet A) : pX Q t x A = Q t x.1 (Subtype.val '' A) :=
  Measure.comap_apply _ Subtype.val_injective
    (fun _ hs => (few_om d).measurableSet.subtype_image hs) _ hA

private theorem few_pXK {Q : ℝ → E d → Measure (E d)} (h : few_K Q) : few_K (pX Q) := by
  refine ⟨Measure.measurable_of_measurable_coe _ fun A hA => ?_, fun t x => ?_⟩
  · simp only [few_pXa Q _ _ hA]
    exact (Measure.measurable_coe ((few_om d).measurableSet.subtype_image hA)).comp
      (h.meas.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)))
  · rw [few_pXa Q _ _ MeasurableSet.univ]
    exact (measure_mono (subset_univ _)).trans (h.mass t x.1)

private theorem few_pXR {Q : ℝ → E d → Measure (E d)} {x : orthant d}
    (h : ∀ t, Q t x.1 (orthant d)ᶜ = 0) (l : ℝ) (w : E d → ℂ) :
    Rq (pX Q) l (fun y => w y.1) x = Rq Q l w x.1 := by
  unfold Rq pX
  congr 1 with t
  have h1 : ∀ᵐ y ∂Q t x.1, y ∈ orthant d := h t
  rw [integral_subtype_comap (few_om d).measurableSet, Measure.restrict_eq_self_of_ae_mem h1]

section KDsec

/-- If the resolvent has no eigenvalue on the kernel of the eigenmeasure, then the discretised
resolvents have at most one eigenvalue away from zero. -/
private theorem few_eigs (K : KD d c p q) (hS : SG (pX p)) {r : ℝ} {φ : orthant d →ᵇ ℝ}
    {μ : Measure (orthant d)} (hP : Perron (pX p) r φ μ) {Θ : E d → ℝ}
    (hΘ : ContDiffOn ℝ 2 Θ (orthant d)) {l : ℝ} (hl : 0 < l)
    (hno : ∀ (v : orthant d →ᵇ ℂ) (κ : ℂ), κ ≠ 0 → ∫ y, v y ∂μ = 0 →
      (∀ x, Rq (pX p) l v x = κ * v x) → v = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
      ((eigs (Mat q Θ l n m)).filter fun κ => δ < ‖κ‖).card ≤ 1 ∧
      ∀ κ ∈ eigs (Mat q Θ l n m), ‖κ‖ ≤ 1 / l + δ := by
  by_contra! hcon
  have H : ∀ j : ℕ, ∃ n, j + 1 ≤ n ∧
      few_P (q (lo d n) (hi d n)) (box (lo d n) (hi d n)) l (1 / ((j : ℝ) + 1)) δ := by
    intro j
    obtain ⟨n, hn, h⟩ := hcon (j + 1)
    obtain ⟨m₀, hm₀⟩ := few_data K hΘ.continuousOn hl (by omega : 1 ≤ n)
      (by positivity : 0 < min δ (1 / ((j : ℝ) + 1))) hδ
    obtain ⟨m, hm, h2⟩ := h m₀
    obtain ⟨h3, h4⟩ := hm₀ m hm
    obtain ⟨w₁, w₂, k₁, k₂, β, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h4 fun h5 => by
      obtain ⟨κ, hκ, h6⟩ := h2 h5
      linarith [h3 κ hκ, min_le_left δ (1 / ((j : ℝ) + 1))]
    exact ⟨n, hn, w₁, w₂, k₁, k₂, β, a1, a2, a3, a4, a5, a6, a7,
      fun x => (a8 x).trans (min_le_right _ _), fun x => (a9 x).trans (min_le_right _ _), a10⟩
  choose n hn w₁ w₂ k₁ k₂ β m₁ m₂ b₁ b₂ h0 hk₁ hk₂ h₁ h₂ h4 using H
  have : LocallyCompactSpace (orthant d) := (few_om d).locallyCompactSpace
  have := hP.prob
  obtain ⟨ρ, hρ⟩ := few_rho hS hP hl
  have hnt : Tendsto n atTop atTop := tendsto_atTop_mono (fun j => (Nat.le_succ j).trans (hn j))
    tendsto_id
  have hQ := fun j => few_Kq K (n j)
  have hsub : ∀ j, box (lo d (n j)) (hi d (n j)) ⊆ orthant d := fun j =>
    (few_boxIcc _).trans (few_Icc _)
  have hR := fun j (x : orthant d) (w : E d → ℂ) =>
    few_pXR (Q := q (lo d (n j)) (hi d (n j))) (x := x)
    (fun t => measure_mono_null (compl_subset_compl.2 (hsub j)) (K.q_supp _ _ t x.1)) l w
  have h4' : ∀ (j : ℕ) (a b : ℂ) (s : ℝ),
      (∀ x : orthant d, ‖a * w₁ j x.1 + b * w₂ j x.1‖ ≤ s) → ‖a‖ ≤ 3 * s ∧ ‖b‖ ≤ 3 * s := by
    refine fun j a b s hs => h4 j a b s fun x => ?_
    by_cases hx : x ∈ box (lo d (n j)) (hi d (n j))
    · exact hs ⟨x, hsub j hx⟩
    · rw [(h0 j x hx).1, (h0 j x hx).2, mul_zero, mul_zero, add_zero, norm_zero]
      exact (norm_nonneg _).trans (hs ⟨fun _ => 1, fun _ => one_pos⟩)
  have he : ∀ j : ℕ, 1 / ((j : ℝ) + 1) ≤ 1 := fun j => by
    rw [div_le_one (by positivity)]; linarith [j.cast_nonneg (α := ℝ)]
  have hT : ∀ (Q : ℝ → E d → Measure (E d)) (w v : E d → ℂ) (e : ℝ), few_K Q →
      (∀ x, ‖w x‖ ≤ 1) → e ≤ 1 → (∀ x, ‖Rq Q l w x - v x‖ ≤ e) → ∀ x, ‖v x‖ ≤ 1 / l + 1 :=
    fun Q w v e hQ hw he h x => by
      have h1 := (norm_sub_rev _ _).le.trans (h x)
      linarith [norm_le_norm_add_norm_sub' (v x) (Rq Q l w x), few_Rbd hQ hl hw x]
  have t₁ := fun j => h4 j (k₁ j) 0 _ fun x => by
    simpa using hT _ _ _ _ (hQ j) (b₁ j) (he j) (h₁ j) x
  have t₂ := fun j => h4 j (β j) (k₂ j) _ fun x => by
    simpa [add_comm] using hT _ _ _ _ (hQ j) (b₂ j) (he j) (h₂ j) x
  refine few_abs hS (Q := fun j => pX (q (lo d (n j)) (hi d (n j)))) (fun j => few_pXK (hQ j))
    (fun j t x => Measure.le_iff.2 fun A hA => ?_) (fun t x => ?_) hl hρ hno
    (w₁ := fun j x => w₁ j x.1) (w₂ := fun j x => w₂ j x.1)
    (fun j => (m₁ j).comp measurable_subtype_coe) (fun j => (m₂ j).comp measurable_subtype_coe)
    (fun j x => b₁ j x.1) (fun j x => b₂ j x.1) hδ (fun j => (hk₁ j).le) (fun j => (hk₂ j).le)
    (fun j => (t₁ j).1) (fun j => (t₂ j).2) (fun j => (t₂ j).1)
    tendsto_one_div_add_atTop_nhds_zero_nat (fun j x => ?_) (fun j x => ?_) h4'
  · rw [few_pXa _ _ _ hA, few_pXa _ _ _ hA]
    exact K.q_le _ _ (few_lo _) t x.1 _
  · simp only [few_pXa _ _ _ MeasurableSet.univ]
    exact (K.q_exh t x.1 x.2 _ ((few_om d).measurableSet.subtype_image .univ)).comp hnt
  · rw [hR]; exact h₁ j x.1
  · rw [hR]; exact h₂ j x.1

end KDsec

end

section

/-! Lower bound for traces: basic facts on resolvents of bounded functions. -/

variable {d : ℕ}

section blkR

variable {Q : ℝ → E d → Measure (E d)}

private theorem blk_int (h1 : ∀ t x, Q t x univ ≤ 1) {g : E d → ℝ} (hg : Measurable g) {G : ℝ}
    (hG : ∀ x, |g x| ≤ G) (t : ℝ) (x : E d) : Integrable g (Q t x) := by
  have : IsFiniteMeasure (Q t x) := ⟨(h1 t x).trans_lt ENNReal.one_lt_top⟩
  exact Integrable.of_bound hg.aestronglyMeasurable G
    (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hG y))

private theorem blk_abs (h1 : ∀ t x, Q t x univ ≤ 1) {g : E d → ℝ} {G : ℝ}
    (hG : ∀ x, |g x| ≤ G) (t : ℝ) (x : E d) : |∫ y, g y ∂Q t x| ≤ G := by
  have : IsFiniteMeasure (Q t x) := ⟨(h1 t x).trans_lt ENNReal.one_lt_top⟩
  have h2 : (Q t x).real univ ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (h1 t x)
  have h3 := norm_integral_le_of_norm_le_const (μ := Q t x)
    (ae_of_all _ fun y => (Real.norm_eq_abs (g y)).trans_le (hG y))
  exact h3.trans (mul_le_of_le_one_right ((abs_nonneg _).trans (hG 0)) h2)

private theorem blk_sm (hQ : Measurable fun z : ℝ × E d => Q z.1 z.2) (h1 : ∀ t x, Q t x univ ≤ 1)
    {g : E d → ℝ} (hg : Measurable g) :
    StronglyMeasurable fun z : ℝ × E d => ∫ y, g y ∂Q z.1 z.2 := by
  let κ : ProbabilityTheory.Kernel (ℝ × E d) (E d) := ⟨fun z => Q z.1 z.2, hQ⟩
  have : ProbabilityTheory.IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun z => h1 _ _⟩⟩
  exact StronglyMeasurable.integral_kernel (κ := κ) (f := g) hg.stronglyMeasurable

private theorem blk_ion (hQ : Measurable fun z : ℝ × E d => Q z.1 z.2) (h1 : ∀ t x, Q t x univ ≤ 1)
    {g : E d → ℝ} (hg : Measurable g) {G : ℝ} (hG : ∀ x, |g x| ≤ G) {l : ℝ} (hl : 0 < l)
    (x : E d) : IntegrableOn (fun t => Real.exp (-l * t) • ∫ y, g y ∂Q t x) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hl) 0).smul_bdd G ?_ ?_
  · exact ((blk_sm hQ h1 hg).comp_measurable measurable_prodMk_right).aestronglyMeasurable
  · exact ae_of_all _ fun t => blk_abs h1 hG t x

private theorem blk_Rsm (hQ : Measurable fun z : ℝ × E d => Q z.1 z.2) (h1 : ∀ t x, Q t x univ ≤ 1)
    {g : E d → ℝ} (hg : Measurable g) (l : ℝ) : StronglyMeasurable (Rq Q l g) := by
  refine StronglyMeasurable.integral_prod_left (f := fun t x =>
    Real.exp (-l * t) • ∫ y, g y ∂Q t x) ?_
  exact (by fun_prop : Measurable fun z : ℝ × E d =>
    Real.exp (-l * z.1)).stronglyMeasurable.smul (blk_sm hQ h1 hg)

private theorem blk_Rabs (h1 : ∀ t x, Q t x univ ≤ 1)
    {g : E d → ℝ} {G : ℝ} (hG : ∀ x, |g x| ≤ G) {l : ℝ} (hl : 0 < l)
    (x : E d) : |Rq Q l g x| ≤ G / l := by
  have h := norm_integral_le_of_norm_le
    (f := fun t => Real.exp (-l * t) • ∫ y, g y ∂Q t x)
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hl) 0).mul_const G)
    (ae_of_all _ fun t => by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (blk_abs h1 hG t x) (Real.exp_pos _).le)
  refine h.trans (le_of_eq ?_)
  rw [integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos hl)]
  simp
  ring

private theorem blk_Rsum (hQ : Measurable fun z : ℝ × E d => Q z.1 z.2) (h1 : ∀ t x, Q t x univ ≤ 1)
    {ι : Type*} (s : Finset ι) (a : ι → ℝ) {g : ι → E d → ℝ} (hg : ∀ i, Measurable (g i)) {G : ℝ}
    (hG : ∀ i x, |g i x| ≤ G) {l : ℝ} (hl : 0 < l) (x : E d) :
    Rq Q l (fun y => ∑ i ∈ s, a i * g i y) x = ∑ i ∈ s, a i * Rq Q l (g i) x := by
  unfold Rq
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [smul_eq_mul]
    rw [integral_finsetSum _ fun i _ => (blk_int h1 (hg i) (hG i) t x).const_mul _,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]; ring
  · exact fun i _ => (blk_ion hQ h1 (hg i) (hG i) hl x).const_mul _

private theorem blk_Rnn {g : E d → ℝ} (hg : ∀ x, 0 ≤ g x) (l : ℝ) (x : E d) : 0 ≤ Rq Q l g x :=
  integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (integral_nonneg hg)

private theorem blk_Rmono {Q' : ℝ → E d → Measure (E d)}
    (hQ : Measurable fun z : ℝ × E d => Q z.1 z.2) (h1 : ∀ t x, Q t x univ ≤ 1)
    (hQQ : ∀ t x, Q' t x ≤ Q t x) {g g' : E d → ℝ} (h0 : ∀ x, 0 ≤ g' x) (hgg : ∀ x, g' x ≤ g x)
    (hg : Measurable g) {G : ℝ} (hG : ∀ x, |g x| ≤ G) {l : ℝ} (hl : 0 < l) (x : E d) :
    Rq Q' l g' x ≤ Rq Q l g x := by
  refine integral_mono_of_nonneg (ae_of_all _ fun t => mul_nonneg (Real.exp_pos _).le
    (integral_nonneg h0)) (blk_ion hQ h1 hg hG hl x) (ae_of_all _ fun t => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hi := blk_int h1 hg hG t x
  exact (integral_mono_of_nonneg (ae_of_all _ h0) (hi.mono_measure (hQQ t x))
    (ae_of_all _ hgg)).trans (integral_mono_measure (hQQ t x)
      (ae_of_all _ fun y => (h0 y).trans (hgg y)) hi)

end blkR

private theorem blk_q1 {c : E d → E d} {p : ℝ → E d → Measure (E d)}
    {q : E d → E d → ℝ → E d → Measure (E d)} (K : KD d c p q) {α β : E d}
    (hα : ∀ i, 0 < α i) (t : ℝ) (x : E d) : q α β t x univ ≤ 1 :=
  (K.q_le α β hα t x univ).trans (K.p_le t x)

end

section

/-! Lower bound for traces: the numerical angle of the conjugated resolvent. -/

variable {d : ℕ}

private theorem blk_op : IsOpen (orthant d) := by
  have : orthant d = Set.pi univ fun _ => Ioi 0 := by ext x; simp [orthant]
  rw [this]
  exact isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi

private theorem blk_bm (α β : E d) : MeasurableSet (box α β) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

private theorem blk_bI (α β : E d) : box α β ⊆ Icc α β := fun _ hx =>
  ⟨fun i => (hx i trivial).1.le, fun i => (hx i trivial).2.le⟩

private theorem blk_IO {α β : E d} (hα : ∀ i, 0 < α i) : Icc α β ⊆ orthant d := fun _ hx i =>
  (hα i).trans_le (hx.1 i)

private theorem blk_pdc {f : E d → ℝ} (hf : ContDiffOn ℝ 1 f (orthant d)) (i : Fin d) :
    ContinuousOn (pd i f) (orthant d) :=
  (hf.continuousOn_fderiv_of_isOpen blk_op le_rfl).clm_apply continuousOn_const

private theorem blk_pd1 {f : E d → ℝ} (hf : ContDiffOn ℝ 2 f (orthant d)) (i : Fin d) :
    ContDiffOn ℝ 1 (pd i f) (orthant d) :=
  (hf.fderiv_of_isOpen blk_op (by norm_num [one_add_one_eq_two])).clm_apply contDiffOn_const

private theorem blk_ic {α β : E d} (hα : ∀ i, 0 < α i) {F : E d → ℝ}
    (hF : ContinuousOn F (orthant d)) : IntegrableOn F (box α β) :=
  ((hF.mono (blk_IO hα)).integrableOn_compact isCompact_Icc).mono_set (blk_bI α β)

private theorem blk_bd {α β : E d} (hα : ∀ i, 0 < α i) {F : E d → ℝ}
    (hF : ContinuousOn F (orthant d)) : ∃ C, 0 ≤ C ∧ ∀ x ∈ box α β, |F x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hF.mono (blk_IO (β := β) hα))
  exact ⟨max C 0, le_max_right _ _, fun x hx =>
    (Real.norm_eq_abs (F x)).ge.trans ((hC x (blk_bI α β hx)).trans (le_max_left _ _))⟩

section blkA

variable {c : E d → E d} {Θ : E d → ℝ}

private theorem blk_f2 {α β : E d} {f : E d → ℝ} (hf : f ∈ SS α β) : ContDiffOn ℝ 2 f (orthant d) :=
  (contDiff_infty.1 (SS_contDiff hf) 2).contDiffOn

private theorem blk_LLc (hc : ContDiffOn ℝ 1 c (orthant d)) {α β : E d} {f : E d → ℝ}
    (hf : f ∈ SS α β) : ContinuousOn (LL c f) (orthant d) := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  exact ((blk_pdc (blk_pd1 (blk_f2 hf) i) i).div_const _).add
    ((continuousOn_pi.1 hc.continuousOn i).mul (blk_pdc ((blk_f2 hf).of_le one_le_two) i))

private theorem blk_Wc (hc : ContDiffOn ℝ 1 c (orthant d)) (hΘ : ContDiffOn ℝ 2 Θ (orthant d)) :
    ContinuousOn (Wth c Θ) (orthant d) := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  have h := blk_pdc (hΘ.of_le one_le_two) i
  exact (((blk_pdc (contDiffOn_pi.1 hc i) i).div_const _).sub ((h.pow 2).div_const _)).sub
    ((continuousOn_pi.1 hc.continuousOn i).mul h)

/-- Energy density. -/
private def blk_e (c : E d → E d) (Θ : E d → ℝ) (l : ℝ) (f : E d → ℝ) (x : E d) : ℝ :=
  (∑ i, (pd i (fun y => Real.exp (-Θ y) * f y) x) ^ 2 / 2) +
    (Wth c Θ x + l) * (Real.exp (-Θ x) * f x) ^ 2

private theorem blk_ec (hc : ContDiffOn ℝ 1 c (orthant d)) (hΘ : ContDiffOn ℝ 2 Θ (orthant d))
    {α β : E d} {f : E d → ℝ} (hf : f ∈ SS α β) (l : ℝ) :
    ContinuousOn (blk_e c Θ l f) (orthant d) := by
  have h : ContDiffOn ℝ 2 (fun y => Real.exp (-Θ y) * f y) (orthant d) :=
    hΘ.neg.exp.mul (blk_f2 hf)
  exact (continuousOn_finsetSum _ fun i _ =>
    ((blk_pdc (h.of_le one_le_two) i).pow 2).div_const _).add
    (((blk_Wc hc hΘ).add continuousOn_const).mul (h.continuousOn.pow 2))

private theorem blk_pt {ε C b v w v' w' : ℝ} (hε : 0 < ε) (hb : |b| ≤ C) :
    |b * (v * w' - w * v')| ≤
      ε * (v' ^ 2 / 2 + w' ^ 2 / 2) + C ^ 2 / (2 * ε) * (v ^ 2 + w ^ 2) := by
  have key : ∀ s t : ℝ, |b * (s * t)| ≤ ε * (t ^ 2 / 2) + C ^ 2 / (2 * ε) * s ^ 2 := by
    intro s t
    have h1 : |b * (s * t)| ≤ C * |s| * |t| := by
      rw [abs_mul, abs_mul, ← mul_assoc]
      gcongr
    have h2 : 0 ≤ (ε * |t| - C * |s|) ^ 2 / (2 * ε) := by positivity
    have h3 : (ε * |t| - C * |s|) ^ 2 / (2 * ε) =
        ε * (t ^ 2 / 2) + C ^ 2 / (2 * ε) * s ^ 2 - C * |s| * |t| := by
      rw [← sq_abs t, ← sq_abs s]
      field_simp
      ring
    linarith
  have h := abs_sub (b * (v * w')) (b * (w * v'))
  rw [← mul_sub] at h
  linarith [key v w', key w v']

/-- Pointwise comparison of the antisymmetric part with the energy density. -/
private theorem blk_dens {ε C l : ℝ} (hε : 0 < ε) (hl : C + d * C ^ 2 / (2 * ε ^ 2) ≤ l) {x : E d}
    (hW : |Wth c Θ x| ≤ C) (hb : ∀ i, |c x i + pd i Θ x| ≤ C) (f g : E d → ℝ) :
    |∑ i, (c x i + pd i Θ x) *
        (Real.exp (-Θ x) * f x * pd i (fun y => Real.exp (-Θ y) * g y) x -
          Real.exp (-Θ x) * g x * pd i (fun y => Real.exp (-Θ y) * f y) x)| ≤
      ε * (blk_e c Θ l f x + blk_e c Θ l g x) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => blk_pt hε (hb i)).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold blk_e
  set v := Real.exp (-Θ x) * f x
  set w := Real.exp (-Θ x) * g x
  have h1 : d * C ^ 2 / (2 * ε ^ 2) ≤ Wth c Θ x + l := by linarith [(abs_le.1 hW).1]
  have h2 : (d : ℝ) * (C ^ 2 / (2 * ε) * (v ^ 2 + w ^ 2)) =
      ε * (d * C ^ 2 / (2 * ε ^ 2) * (v ^ 2 + w ^ 2)) := by field_simp
  have h3 : ε * (d * C ^ 2 / (2 * ε ^ 2) * (v ^ 2 + w ^ 2)) ≤
      ε * ((Wth c Θ x + l) * (v ^ 2 + w ^ 2)) := by gcongr
  rw [h2]
  linarith

end blkA

end

section

/-! Lower bound for traces: the angle condition for the resolvent of a box. -/

variable {d : ℕ}

/-- The weight `exp Θ` cut off outside a box. -/
private def blk_W (Θ : E d → ℝ) (α β : E d) : E d → ℝ :=
  (box α β).indicator fun y => Real.exp (Θ y)

private theorem blk_Wm {Θ : E d → ℝ} (hΘ : ContDiffOn ℝ 2 Θ (orthant d)) {α β : E d}
    (hα : ∀ i, 0 < α i) : Measurable (blk_W Θ α β) := by
  classical
  have h : ContinuousOn (fun y => Real.exp (Θ y)) (box α β) :=
    (hΘ.continuousOn.mono ((blk_bI α β).trans (blk_IO hα))).rexp
  have := h.measurable_piecewise (g := 0) continuousOn_const (blk_bm α β)
  rwa [Set.piecewise_eq_indicator] at this

private theorem blk_W0 (Θ : E d → ℝ) (α β x : E d) : 0 ≤ blk_W Θ α β x :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x

private theorem blk_Wb {Θ : E d → ℝ} (hΘ : ContDiffOn ℝ 2 Θ (orthant d)) {α β : E d}
    (hα : ∀ i, 0 < α i) : ∃ C, 0 ≤ C ∧ ∀ x, |blk_W Θ α β x| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := blk_bd (β := β) hα hΘ.continuousOn.rexp
  refine ⟨C, hC0, fun x => ?_⟩
  by_cases hx : x ∈ box α β
  · simpa [blk_W, hx] using hC x hx
  · simpa [blk_W, hx] using hC0

/-- The bilinear form of the conjugated resolvent. -/
private def blk_B (Θ : E d → ℝ) (α β : E d) (Q : ℝ → E d → Measure (E d)) (l : ℝ) (G H : E d → ℝ) :
    ℝ :=
  ∫ x in box α β, Real.exp (-Θ x) * (Rq Q l (fun y => blk_W Θ α β y * G y) x * H x)

/-- The approximation provided by `approx`. -/
private def blk_ap (c : E d → E d) (α β : E d) (Q : ℝ → E d → Measure (E d)) (l : ℝ) (g : E d → ℝ)
    (f : ℕ → E d → ℝ) : Prop :=
  (∀ j, f j ∈ SS α β) ∧
    (∃ M : ℝ, ∀ j, ∀ x ∈ box α β, |l * f j x - LL c (f j) x| ≤ M ∧ |f j x| ≤ M) ∧
    (∀ᵐ x ∂volume.restrict (box α β),
      Tendsto (fun j => l * f j x - LL c (f j) x) atTop (𝓝 (g x))) ∧
    ∀ x ∈ box α β, Tendsto (fun j => f j x) atTop (𝓝 (Rq Q l g x))

variable {c : E d → E d} {p : ℝ → E d → Measure (E d)}
  {q : E d → E d → ℝ → E d → Measure (E d)} {Θ : E d → ℝ}

private theorem blk_tc (hc : ContDiffOn ℝ 1 c (orthant d)) (hΘ : ContDiffOn ℝ 2 Θ (orthant d))
    {α β : E d} {f h : E d → ℝ} (hf : f ∈ SS α β) (hh : h ∈ SS α β) (l : ℝ) :
    ContinuousOn (fun x => Real.exp (-2 * Θ x) * (f x * (l * h x - LL c h x))) (orthant d) :=
  (continuousOn_const.mul hΘ.continuousOn).rexp.mul ((blk_f2 hf).continuousOn.mul
    ((continuousOn_const.mul (blk_f2 hh).continuousOn).sub (blk_LLc hc hh)))

private theorem blk_lim (hc : ContDiffOn ℝ 1 c (orthant d)) (hΘ : ContDiffOn ℝ 2 Θ (orthant d))
    {α β : E d} (hα : ∀ i, 0 < α i) {Q : ℝ → E d → Measure (E d)} {l : ℝ} {G H : E d → ℝ}
    {f h : ℕ → E d → ℝ} (hf : blk_ap c α β Q l (fun y => blk_W Θ α β y * G y) f)
    (hh : blk_ap c α β Q l (fun y => blk_W Θ α β y * H y) h) :
    Tendsto (fun j => ∫ x in box α β,
      Real.exp (-2 * Θ x) * (f j x * (l * h j x - LL c (h j) x))) atTop
      (𝓝 (blk_B Θ α β Q l G H)) := by
  obtain ⟨hf1, ⟨M, hM⟩, -, hf4⟩ := hf
  obtain ⟨hh1, ⟨N, hN⟩, hh3, -⟩ := hh
  have hE : ContinuousOn (fun x => Real.exp (-2 * Θ x)) (orthant d) :=
    (continuousOn_const.mul hΘ.continuousOn).rexp
  refine tendsto_integral_of_dominated_convergence
    (fun x => Real.exp (-2 * Θ x) * (M * N)) (fun j => ?_) ?_ (fun j => ?_) ?_
  · exact (blk_ic hα (blk_tc hc hΘ (hf1 j) (hh1 j) l)).aestronglyMeasurable
  · exact (blk_ic hα hE).mul_const _
  · refine (ae_restrict_iff' (blk_bm α β)).2 (ae_of_all _ fun x hx => ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact mul_le_mul (hM j x hx).2 (hN j x hx).1 (norm_nonneg _)
      ((abs_nonneg _).trans (hM j x hx).2)
  · filter_upwards [hh3, ae_restrict_mem (blk_bm α β)] with x h3 hx
    have h5 := ((hf4 x hx).mul h3).const_mul (Real.exp (-2 * Θ x))
    convert h5 using 2
    have : Real.exp (-Θ x) = Real.exp (-2 * Θ x) * Real.exp (Θ x) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    simp only [blk_W, indicator_of_mem hx]
    ring

/-- The numerical angle of the conjugated resolvent is small for large `l`. -/
private theorem blk_angle (K : KD d c p q) (hΘ : ContDiffOn ℝ 2 Θ (orthant d)) {α β : E d}
    (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i) {ε : ℝ} (hε : 0 < ε) :
    ∃ l₁ : ℝ, 0 < l₁ ∧ ∀ l, l₁ ≤ l → ∀ G H : E d → ℝ, Measurable G → Measurable H →
      ∀ B, (∀ x, |G x| ≤ B) → (∀ x, |H x| ≤ B) →
      |blk_B Θ α β (q α β) l H G - blk_B Θ α β (q α β) l G H| ≤
        ε * (blk_B Θ α β (q α β) l G G + blk_B Θ α β (q α β) l H H) := by
  have hc := K.c_smooth
  obtain ⟨C₁, hC₁, h1⟩ := blk_bd (β := β) hα (blk_Wc hc hΘ)
  have h2 : ∀ i, ∃ C, 0 ≤ C ∧ ∀ x ∈ box α β, |c x i + pd i Θ x| ≤ C := fun i =>
    blk_bd hα ((continuousOn_pi.1 hc.continuousOn i).add (blk_pdc (hΘ.of_le one_le_two) i))
  choose C₂ hC₂ h2 using h2
  have hS : 0 ≤ ∑ i, C₂ i := Finset.sum_nonneg fun i _ => hC₂ i
  set C := C₁ + ∑ i, C₂ i
  have hb : ∀ x ∈ box α β, ∀ i, |c x i + pd i Θ x| ≤ C := fun x hx i =>
    (h2 i x hx).trans ((Finset.single_le_sum (fun j _ => hC₂ j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left hC₁))
  have hW : ∀ x ∈ box α β, |Wth c Θ x| ≤ C := fun x hx =>
    (h1 x hx).trans (le_add_of_nonneg_right hS)
  have hC : 0 ≤ C := add_nonneg hC₁ hS
  refine ⟨C + d * C ^ 2 / (2 * ε ^ 2) + 1, by positivity, fun l hl G H hG hH B hGB hHB => ?_⟩
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl
  have hl' := (le_add_of_nonneg_right zero_le_one).trans hl
  obtain ⟨D, hD, hWb⟩ := blk_Wb (β := β) hΘ hα
  have ap : ∀ F : E d → ℝ, Measurable F → (∀ x, |F x| ≤ B) →
      ∃ f, blk_ap c α β (q α β) l (fun y => blk_W Θ α β y * F y) f := fun F hF hFB =>
    approx K hα hαβ hl0 ((blk_Wm hΘ hα).mul hF) (G := D * B) fun x _ => by
      rw [abs_mul]
      exact mul_le_mul (hWb x) (hFB x) (abs_nonneg _) hD
  obtain ⟨f, hf⟩ := ap G hG hGB
  obtain ⟨g, hg⟩ := ap H hH hHB
  refine le_of_tendsto_of_tendsto' ((blk_lim hc hΘ hα hg hf).sub (blk_lim hc hΘ hα hf hg)).abs
    (((blk_lim hc hΘ hα hf hf).add (blk_lim hc hΘ hα hg hg)).const_mul ε) fun j => ?_
  have ic := fun F hF => blk_ic (β := β) (F := F) hα hF
  rw [energy hc hΘ hα hαβ (hf.1 j), energy hc hΘ hα hαβ (hg.1 j),
    ← integral_sub (ic _ (blk_tc hc hΘ (hg.1 j) (hf.1 j) l))
      (ic _ (blk_tc hc hΘ (hf.1 j) (hg.1 j) l))]
  simp_rw [← mul_sub]
  rw [energy_anti hc hΘ hα hαβ (hf.1 j) (hg.1 j), ← Real.norm_eq_abs]
  have e1 := ic _ (blk_ec hc hΘ (hf.1 j) l)
  have e2 := ic _ (blk_ec hc hΘ (hg.1 j) l)
  have e3 : IntegrableOn (fun x => ε * (blk_e c Θ l (f j) x + blk_e c Θ l (g j) x)) (box α β) :=
    (e1.add e2).const_mul ε
  refine (norm_integral_le_of_norm_le e3
    ((ae_restrict_iff' (blk_bm α β)).2 (ae_of_all _ fun x hx => ?_))).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs]
    exact blk_dens hε hl' (hW x hx) (hb x hx) (f j) (g j)
  · rw [integral_const_mul, integral_add e1 e2]
    rfl

end

section

/-! Lower bound for traces: local lower bounds for the killed kernels and their resolvents. -/

variable {d : ℕ}

private instance blk_gp : IsProbabilityMeasure (gau d) := by unfold gau; infer_instance

/-- The cube of side `ρ` with corner `x` in the orthant of directions given by `σ`. -/
private def blk_c (x : E d) (ρ : ℝ) (σ : Fin d → Bool) : Set (E d) :=
  Set.pi univ fun i => if σ i then Ioo (x i) (x i + ρ) else Ioo (x i - ρ) (x i)

private theorem blk_cp {x : E d} {ρ : ℝ} {σ : Fin d → Bool} {y : E d} (hy : y ∈ blk_c x ρ σ)
    (i : Fin d) : |y i - x i| ≤ ρ := by
  have h := hy i trivial
  rw [abs_le]
  dsimp only at h
  split_ifs at h <;> constructor <;> linarith [h.1, h.2]

private theorem blk_co (x : E d) (ρ : ℝ) (σ : Fin d → Bool) : IsOpen (blk_c x ρ σ) :=
  isOpen_set_pi finite_univ fun i _ => by split_ifs <;> exact isOpen_Ioo

private theorem blk_gau (d : ℕ) : ∃ θ : ℝ, 0 < θ ∧ ∀ σ : Fin d → Bool,
    θ ≤ (gau d).real (blk_c 0 1 σ) := by
  set γ := ProbabilityTheory.gaussianReal 0 1
  have hp : ∀ a b : ℝ, a < b → 0 < γ.real (Ioo a b) := fun a b hab => by
    refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
    have := ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero h
    simp [hab.not_ge] at this
  refine ⟨min (γ.real (Ioo 0 1)) (γ.real (Ioo (-1) 0)) ^ d,
    pow_pos (lt_min (hp _ _ one_pos) (hp _ _ (by norm_num))) d, fun σ => ?_⟩
  have h : (gau d).real (blk_c 0 1 σ) =
      ∏ i, γ.real (if σ i then Ioo 0 1 else Ioo (-1) 0) := by
    simp only [measureReal_def, gau, blk_c, Measure.pi_pi, ENNReal.toReal_prod, Pi.zero_apply,
      zero_add, zero_sub, γ]
  rw [h]
  refine (Finset.prod_le_prod₀ (fun _ _ => (lt_min (hp 0 1 one_pos)
    (hp (-1) 0 (by norm_num))).le) fun i _ => ?_).trans' (by simp)
  split_ifs
  · exact min_le_left _ _
  · exact min_le_right _ _

variable {c : E d → E d} {p : ℝ → E d → Measure (E d)}
  {q : E d → E d → ℝ → E d → Measure (E d)} {Θ : E d → ℝ}

private theorem blk_local (K : KD d c p q) {α β : E d} (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ : ∀ σ, θ ≤ (gau d).real (blk_c 0 1 σ)) {S : Set (E d)} {r : ℝ}
    (hr : 0 < r) (hS : ∀ x ∈ S, ∀ y, (∀ i, |y i - x i| < r) → y ∈ box α β) :
    ∃ u, 0 < u ∧ u ≤ 1 ∧ ∀ s, 0 < s → √s ≤ u → ∀ x ∈ S, ∀ σ,
      θ / 2 ≤ (q α β s x).real (blk_c x √s σ) := by
  obtain ⟨C, hC, hq⟩ := q_lower K hα hαβ
  obtain ⟨Z, hZ, hZ1⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_singleton (μ := gau d)) (ENNReal.ofReal (θ / 4))
    (ENNReal.ofReal_pos.2 (by positivity))
  obtain ⟨R, hR0, hR⟩ := hZ.isBounded.exists_pos_norm_le
  have hZ2 : (gau d).real Zᶜ ≤ θ / 4 := ENNReal.toReal_le_of_le_ofReal (by positivity) (hZ1 _ rfl)
  refine ⟨min 1 (min (r / (2 * (R + 1))) (θ / (4 * C))), by positivity, min_le_left _ _,
    fun s hs hsu x hx σ => ?_⟩
  have h0 : 0 < √s := Real.sqrt_pos.2 hs
  have h1 := hsu.trans (min_le_left _ _)
  have h2 := hsu.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 := hsu.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at h2 h3
  have hsr : √s < r := by nlinarith
  have hx0 : x ∈ box α β := hS x hx x fun i => by simpa using hr
  have h4 := hq s ⟨hs.le, (Real.sqrt_le_one.1 h1)⟩ x hx0 (blk_c x √s σ) (blk_co _ _ _)
    fun y hy => hS x hx y fun i => (blk_cp hy i).trans_lt hsr
  have h5 : {y : E d | x + √s • y ∈ blk_c x √s σ} = blk_c 0 1 σ := by
    ext y
    simp only [blk_c, mem_ofPred_eq, mem_univ_pi]
    refine forall_congr' fun i => ?_
    have e1 : √s * y i < √s ↔ y i < 1 := by
      simpa using mul_lt_mul_iff_right₀ (b := y i) (c := 1) h0
    have e2 : -√s < √s * y i ↔ -1 < y i := by
      simpa using mul_lt_mul_iff_right₀ (b := -1) (c := y i) h0
    split_ifs
    · simp [h0, e1]
    · simp only [mem_Ioo, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_sub,
        ← e2]
      constructor
      · exact fun h => ⟨by linarith [h.1], by nlinarith [h.2]⟩
      · exact fun h => ⟨by linarith [h.1], by nlinarith [h.2]⟩
  have h6 : {y : E d | x + √s • y ∉ box α β} ⊆ Zᶜ := fun y hy hyZ => hy <|
    hS x hx _ fun i => by
      have h7 : |y i| ≤ R := (norm_le_pi_norm y i).trans (hR y hyZ)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
        abs_of_pos h0]
      nlinarith [mul_le_mul_of_nonneg_left h7 h0.le]
  have h8 := (measureReal_mono h6 (measure_ne_top (gau d) _)).trans hZ2
  rw [h5] at h4
  linarith [hθ σ]

end

section

/-! Lower bound for traces: the conjugated resolvent on the indicators of small boxes. -/

variable {d : ℕ}

/-- The half open unit cubes along the diagonal. -/
private def blk_C (d a : ℕ) : Set (E d) := {x | ∀ i, (a : ℝ) + 1 ≤ x i ∧ x i < a + 2}

private theorem blk_cC {a : ℕ} {x : E d} (hx : x ∈ blk_C d a) :
    ∃ σ, ∀ ρ ≤ 1 / 2, blk_c x ρ σ ⊆ blk_C d a := by
  classical
  refine ⟨fun i => decide (x i < a + 3 / 2), fun ρ hρ y hy i => ?_⟩
  have h := hy i trivial
  have h1 := hx i
  simp only [decide_eq_true_eq] at h
  split_ifs at h with h2
  · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · exact ⟨by linarith [h.1], by linarith [h.2]⟩

variable {c : E d → E d} {p : ℝ → E d → Measure (E d)}
  {q : E d → E d → ℝ → E d → Measure (E d)} {Θ : E d → ℝ}

private theorem blk_Rlow (K : KD d c p q) (hΘ : ContDiffOn ℝ 2 Θ (orthant d)) {α β : E d}
    (hα : ∀ i, 0 < α i) (hαβ : ∀ i, α i < β i) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ : ∀ σ, θ ≤ (gau d).real (blk_c 0 1 σ)) {J : ℕ}
    (h1 : ∀ i, α i ≤ 1 / 2) (h2 : ∀ i, (J : ℝ) + 2 ≤ β i) :
    ∃ l₂ : ℝ, 0 < l₂ ∧ ∀ l, l₂ ≤ l → ∀ a < J, ∀ x ∈ blk_C d a, ∀ F : E d → ℝ, Measurable F →
      (∀ y, 0 ≤ F y) → (∀ y ∈ blk_C d a, 1 ≤ F y) → (∃ B, ∀ y, |F y| ≤ B) →
      θ / 16 / l ≤ Real.exp (-Θ x) * Rq (q α β) l (fun y => blk_W Θ α β y * F y) x := by
  have hS : ∀ x ∈ ⋃ a < J, blk_C d a, ∀ y, (∀ i, |y i - x i| < 1 / 2) → y ∈ box α β := by
    intro x hx y hy i _
    simp only [mem_iUnion] at hx
    obtain ⟨a, ha, hx⟩ := hx
    have h3 : (a : ℝ) + 1 ≤ J := by exact_mod_cast ha
    have h4 := abs_lt.1 (hy i)
    have h5 := hx i
    have h6 : (0 : ℝ) ≤ a := a.cast_nonneg
    exact ⟨by linarith [h1 i, h4.1, h5.1], by linarith [h2 i, h4.2, h5.2]⟩
  obtain ⟨u, hu0, hu1, hu⟩ := blk_local K hα hαβ hθ0 hθ (by norm_num) hS
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (hΘ.continuousOn.mono (blk_IO (β := β) hα))
  obtain ⟨ρ, hρ, huc⟩ := Metric.uniformContinuousOn_iff.1 huc (1 / 2) (by norm_num)
  set w := min u (min (ρ / 2) (1 / 2))
  have hw : 0 < w := by positivity
  refine ⟨1 / w ^ 2, by positivity, fun l hl a ha x hx F hF hF0 hF1 ⟨B, hB⟩ => ?_⟩
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl
  have hlw : 1 / l ≤ w ^ 2 := (one_div_le hl0 (by positivity)).2 hl
  have hxS : x ∈ ⋃ a < J, blk_C d a := mem_iUnion₂.2 ⟨a, ha, hx⟩
  obtain ⟨σ, hσ⟩ := blk_cC hx
  obtain ⟨D, hD, hWb⟩ := blk_Wb (β := β) hΘ hα
  have hg : Measurable fun y => blk_W Θ α β y * F y := (blk_Wm hΘ hα).mul hF
  have hgb : ∀ y, |blk_W Θ α β y * F y| ≤ D * B := fun y => by
    rw [abs_mul]
    exact mul_le_mul (hWb y) (hB y) (abs_nonneg _) hD
  have hg0 : ∀ y, 0 ≤ blk_W Θ α β y * F y := fun y => mul_nonneg (blk_W0 _ _ _ _) (hF0 y)
  have hexp : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have key : ∀ t ∈ Ioc 0 (1 / l), Real.exp (Θ x) * (θ / 16) ≤
      Real.exp (-l * t) • ∫ y, blk_W Θ α β y * F y ∂q α β t x := by
    intro t ht
    have ht1 : √t ≤ w := Real.sqrt_le_iff.2 ⟨hw.le, ht.2.trans hlw⟩
    have h3 := hu t ht.1 (ht1.trans (min_le_left _ _)) x hxS σ
    have h4 : √t ≤ ρ / 2 := ht1.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h5 : √t ≤ 1 / 2 := ht1.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hxb : x ∈ box α β := hS x hxS x fun i => by norm_num
    have hfin : IsFiniteMeasure (q α β t x) :=
      ⟨(blk_q1 K hα t x).trans_lt ENNReal.one_lt_top⟩
    have hi := blk_int (blk_q1 K (β := β) hα) hg hgb t x
    have h6 : Real.exp (Θ x) / 2 * (q α β t x).real (blk_c x √t σ) ≤
        ∫ y, blk_W Θ α β y * F y ∂q α β t x := by
      refine le_trans ?_ (setIntegral_le_integral (s := blk_c x √t σ) hi (ae_of_all _ hg0))
      refine setIntegral_ge_of_const_le_real (blk_co _ _ _).measurableSet
        (measure_ne_top _ _) (fun y hy => ?_) hi.integrableOn
      have hyb : y ∈ box α β := hS y (mem_iUnion₂.2 ⟨a, ha, hσ _ h5 hy⟩) y fun i => by norm_num
      have h7 : dist y x < ρ := ((dist_pi_le_iff (Real.sqrt_nonneg t)).2 fun i => by
        rw [Real.dist_eq]; exact blk_cp hy i).trans_lt (by linarith)
      have h8 := huc y (blk_bI _ _ hyb) x (blk_bI _ _ hxb) h7
      rw [Real.dist_eq, abs_lt] at h8
      have h9 : Real.exp (Θ x) / 2 ≤ blk_W Θ α β y := by
        rw [blk_W, indicator_of_mem hyb]
        calc Real.exp (Θ x) / 2 ≤ Real.exp (Θ x) * Real.exp (-(1 / 2)) := by
              rw [div_eq_mul_one_div]; gcongr
          _ = Real.exp (Θ x + -(1 / 2)) := (Real.exp_add _ _).symm
          _ ≤ _ := Real.exp_le_exp.2 (by linarith [h8.1])
      exact h9.trans (le_mul_of_one_le_right (blk_W0 _ _ _ _) (hF1 y (hσ _ h5 hy)))
    have h10 : (1 : ℝ) / 4 ≤ Real.exp (-l * t) := by
      have h11 : l * t ≤ 1 := by
        have := mul_le_mul_of_nonneg_left ht.2 hl0.le
        rwa [mul_one_div_cancel hl0.ne'] at this
      calc (1 : ℝ) / 4 ≤ Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) := by nlinarith
        _ = Real.exp (-(1 / 2) + -(1 / 2)) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    calc Real.exp (Θ x) * (θ / 16) = 1 / 4 * (Real.exp (Θ x) / 2 * (θ / 2)) := by ring
      _ ≤ _ := mul_le_mul h10 (h6.trans' (by gcongr)) (by positivity) (Real.exp_pos _).le
  have hion := blk_ion (K.q_meas α β) (blk_q1 K hα) hg hgb hl0 x
  have h12 : Real.exp (Θ x) * (θ / 16) * (1 / l) ≤
      Rq (q α β) l (fun y => blk_W Θ α β y * F y) x := by
    have h13 : IntegrableOn (fun t => Real.exp (-l * t) • ∫ y, blk_W Θ α β y * F y ∂q α β t x)
      (Ioc 0 (1 / l)) := hion.mono_set Ioc_subset_Ioi_self
    have h14 := setIntegral_ge_of_const_le_real measurableSet_Ioc (by simp) key h13
    rw [Real.volume_real_Ioc_of_le (by positivity), sub_zero] at h14
    exact h14.trans (setIntegral_mono_set hion (ae_of_all _ fun t =>
      mul_nonneg (Real.exp_pos _).le (integral_nonneg hg0)) (ae_of_all _ Ioc_subset_Ioi_self))
  calc θ / 16 / l = Real.exp (-Θ x) * (Real.exp (Θ x) * (θ / 16) * (1 / l)) := by
        rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]; simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h12 (Real.exp_pos _).le

end

section

/-! Lower bound for traces: the discretised resolvent acts on step functions. -/

variable {d : ℕ}

private theorem blk_cu (m : ℕ) (I : Fin d → Fin (4 ^ m)) : cube m I =
    Set.pi univ fun i => Ico (((I i : ℕ) : ℝ) / 2 ^ m) ((((I i : ℕ) : ℝ) + 1) / 2 ^ m) := by
  ext x
  simp [cube]

private theorem blk_cm (m : ℕ) (I : Fin d → Fin (4 ^ m)) (α β : E d) :
    MeasurableSet (cube m I ∩ box α β) := by
  rw [blk_cu]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).inter (blk_bm α β)

private theorem blk_vol (m : ℕ) (I : Fin d → Fin (4 ^ m)) :
    ((2 : ℝ) ^ m) ^ d * (volume : Measure (E d)).real (cube m I) = 1 := by
  have h : ∀ x : ℝ, (x + 1) / 2 ^ m - x / 2 ^ m = 1 / 2 ^ m := fun x => by ring
  rw [blk_cu, measureReal_def, volume_pi_pi, ENNReal.toReal_prod]
  simp only [Real.volume_Ico, h]
  rw [Finset.prod_const, ENNReal.toReal_ofReal (by positivity)]
  simp

/-- Step functions on cubes, cut off outside a box. -/
private def blk_st (α β : E d) (m : ℕ) (h : (Fin d → Fin (4 ^ m)) → ℝ) (y : E d) : ℝ :=
  ∑ J, h J * (cube m J ∩ box α β).indicator 1 y

private theorem blk_i1 (s : Set (E d)) (y : E d) : |s.indicator (1 : E d → ℝ) y| ≤ 1 := by
  by_cases h : y ∈ s <;> simp [h]

private theorem blk_sb (α β : E d) (m : ℕ) (h : (Fin d → Fin (4 ^ m)) → ℝ) (y : E d) :
    |blk_st α β m h y| ≤ ∑ J, |h J| :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J _ => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (blk_i1 _ y))

private theorem blk_im (m : ℕ) (I : Fin d → Fin (4 ^ m)) (α β : E d) :
    Measurable ((cube m I ∩ box α β).indicator (1 : E d → ℝ)) :=
  measurable_one.indicator (blk_cm m I α β)

private theorem blk_sm1 (α β : E d) (m : ℕ) (h : (Fin d → Fin (4 ^ m)) → ℝ) :
    Measurable (blk_st α β m h) :=
  Finset.measurable_sum _ fun J _ => (blk_im m J α β).const_mul _

variable {c : E d → E d} {p : ℝ → E d → Measure (E d)}
  {q : E d → E d → ℝ → E d → Measure (E d)} {Θ : E d → ℝ}

private theorem blk_RI (K : KD d c p q) (hΘ : ContDiffOn ℝ 2 Θ (orthant d)) {α β : E d}
    (hα : ∀ i, 0 < α i) {l : ℝ} (hl : 0 < l) {g : E d → ℝ} (hg : Measurable g) {G : ℝ}
    (hG : ∀ x, |g x| ≤ G) :
    IntegrableOn (fun x => Real.exp (-Θ x) * Rq (q α β) l g x) (box α β) :=
  (blk_ic hα hΘ.continuousOn.neg.rexp).mul_bdd (c := G / l)
    (blk_Rsm (K.q_meas α β) (blk_q1 K hα) hg l).aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (blk_Rabs (blk_q1 K hα) hG hl x))

private theorem blk_Wi (m : ℕ) (J : Fin d → Fin (4 ^ m)) (Θ : E d → ℝ) (α β : E d) :
    ((cube m J ∩ box α β).indicator fun y => Real.exp (Θ y)) =
      fun y => blk_W Θ α β y * (cube m J ∩ box α β).indicator 1 y := by
  ext y
  by_cases h : y ∈ cube m J ∩ box α β
  · simp [h, blk_W, h.2]
  · simp [h]

private theorem blk_lod (n : ℕ) (i : Fin d) : 0 < lo d n i := by simp [lo]

private theorem blk_mv (K : KD d c p q) (hΘ : ContDiffOn ℝ 2 Θ (orthant d)) {l : ℝ} (hl : 0 < l)
    (n m : ℕ) (h : (Fin d → Fin (4 ^ m)) → ℝ) (I : Fin d → Fin (4 ^ m)) :
    (Mat q Θ l n m).mulVec h I = ((2 : ℝ) ^ m) ^ d *
      ∫ x in cube m I ∩ box (lo d n) (hi d n), Real.exp (-Θ x) * Rq (q (lo d n) (hi d n)) l
        (fun y => blk_W Θ (lo d n) (hi d n) y * blk_st (lo d n) (hi d n) m h y) x := by
  obtain ⟨D, hD, hWb⟩ := blk_Wb (β := hi d n) hΘ (blk_lod n)
  have hg : ∀ J : Fin d → Fin (4 ^ m), Measurable fun y => blk_W Θ (lo d n) (hi d n) y *
      (cube m J ∩ box (lo d n) (hi d n)).indicator 1 y := fun J =>
    (blk_Wm hΘ (blk_lod n)).mul (blk_im m J _ _)
  have hG : ∀ (J : Fin d → Fin (4 ^ m)) y, |blk_W Θ (lo d n) (hi d n) y *
      (cube m J ∩ box (lo d n) (hi d n)).indicator 1 y| ≤ D := fun J y => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (blk_i1 _ y)).trans (hWb y)
  have e : (fun y => blk_W Θ (lo d n) (hi d n) y * blk_st (lo d n) (hi d n) m h y) =
      fun y => ∑ J, h J * (blk_W Θ (lo d n) (hi d n) y *
        (cube m J ∩ box (lo d n) (hi d n)).indicator 1 y) := by
    ext y
    rw [blk_st, Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ => by ring
  simp_rw [e, blk_Rsum (K.q_meas _ _) (blk_q1 K (blk_lod n)) Finset.univ h hg hG hl,
    Finset.mul_sum]
  rw [integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun J _ => ?_
    unfold Mat
    dsimp only
    rw [blk_Wi, mul_assoc, mul_comm _ (h J), ← integral_const_mul]
    congr 2
    ext x
    ring
  · intro J _
    have := ((blk_RI K hΘ (β := hi d n) (blk_lod n) hl (hg J) (hG J)).mono_set
      (inter_subset_right (s := cube m I))).const_mul (h J)
    exact this.congr (ae_of_all _ fun x => by ring)

private theorem blk_bil (K : KD d c p q) (hΘ : ContDiffOn ℝ 2 Θ (orthant d)) {l : ℝ} (hl : 0 < l)
    (n m : ℕ) (h g : (Fin d → Fin (4 ^ m)) → ℝ) :
    ∑ I, (Mat q Θ l n m).mulVec h I * g I = ((2 : ℝ) ^ m) ^ d *
      blk_B Θ (lo d n) (hi d n) (q (lo d n) (hi d n)) l (blk_st (lo d n) (hi d n) m h)
        (blk_st (lo d n) (hi d n) m g) := by
  obtain ⟨D, hD, hWb⟩ := blk_Wb (β := hi d n) hΘ (blk_lod n)
  have hI := blk_RI K hΘ (β := hi d n) (blk_lod n) hl (g := fun y => blk_W Θ (lo d n) (hi d n) y *
    blk_st (lo d n) (hi d n) m h y) (G := D * ∑ J, |h J|)
    ((blk_Wm hΘ (blk_lod n)).mul (blk_sm1 _ _ m h)) fun x => by
      rw [abs_mul]
      exact mul_le_mul (hWb x) (blk_sb _ _ m h x) (abs_nonneg _) hD
  simp_rw [blk_mv K hΘ hl, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  unfold blk_B
  set R := Rq (q (lo d n) (hi d n)) l
    (fun y => blk_W Θ (lo d n) (hi d n) y * blk_st (lo d n) (hi d n) m h y)
  have e : ∀ x, Real.exp (-Θ x) * (R x * blk_st (lo d n) (hi d n) m g x) =
      ∑ I, (cube m I ∩ box (lo d n) (hi d n)).indicator
        (fun x => Real.exp (-Θ x) * R x * g I) x := by
    intro x
    rw [blk_st, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hx : x ∈ cube m I ∩ box (lo d n) (hi d n)
    · simp only [indicator_of_mem hx, Pi.one_apply]; ring
    · simp [hx]
  simp_rw [e]
  rw [integral_finsetSum _ fun I _ => (hI.mul_const (g I)).indicator (blk_cm m I _ _)]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [integral_indicator (blk_cm m I _ _), Measure.restrict_restrict (blk_cm m I _ _),
    inter_assoc, inter_self, integral_mul_const]

private theorem blk_nn (l : ℝ) (n m : ℕ) (I J : Fin d → Fin (4 ^ m)) : 0 ≤ Mat q Θ l n m I J :=
  mul_nonneg (by positivity) (integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le
    (blk_Rnn (indicator_nonneg fun _ _ => (Real.exp_pos _).le) l x))

private theorem blk_bb {n n' : ℕ} (h : n ≤ n') : box (lo d n) (hi d n) ⊆ box (lo d n') (hi d n') :=
  Set.pi_mono fun i _ => Ioo_subset_Ioo
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
    (pow_le_pow_right₀ one_le_two h)

private theorem blk_Mle (K : KD d c p q) (hΘ : ContDiffOn ℝ 2 Θ (orthant d)) {l : ℝ} (hl : 0 < l)
    {n n' : ℕ} (h : n ≤ n') (m : ℕ) (I J : Fin d → Fin (4 ^ m)) :
    Mat q Θ l n m I J ≤ Mat q Θ l n' m I J := by
  obtain ⟨D, hD, hWb⟩ := blk_Wb (β := hi d n') hΘ (blk_lod n')
  have hg : Measurable ((cube m J ∩ box (lo d n') (hi d n')).indicator
      fun y => Real.exp (Θ y)) := by
    rw [blk_Wi]; exact (blk_Wm hΘ (blk_lod n')).mul (blk_im m J _ _)
  have hG : ∀ y, |(cube m J ∩ box (lo d n') (hi d n')).indicator
      (fun y => Real.exp (Θ y)) y| ≤ D := fun y => by
    rw [blk_Wi, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (blk_i1 _ y)).trans (hWb y)
  have hs := inter_subset_inter_right (cube m I) (blk_bb (d := d) h)
  have h0 : ∀ k : ℕ, ∀ y, 0 ≤ (cube m J ∩ box (lo d k) (hi d k)).indicator
      (fun y => Real.exp (Θ y)) y := fun k y => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) y
  have hI := (blk_RI K hΘ (β := hi d n') (blk_lod n') hl hg hG).mono_set
    (inter_subset_right (s := cube m I))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (Real.exp_pos _).le
    (blk_Rnn (h0 n) l x)) (hI.mono_set hs) (ae_of_all _ fun x =>
      mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)).trans
    (setIntegral_mono_set hI (ae_of_all _ fun x => mul_nonneg (Real.exp_pos _).le
      (blk_Rnn (h0 n') l x)) (ae_of_all _ hs))
  exact blk_Rmono (K.q_meas _ _) (blk_q1 K (blk_lod n'))
    (K.q_mono _ _ _ _ (blk_lod n') (blk_bb h)) (h0 n)
    (indicator_le_indicator_of_subset (inter_subset_inter_right _ (blk_bb h))
      fun _ => (Real.exp_pos _).le) hg hG hl x

end

section

/-! Lower bound for traces of powers of the discretised resolvent. -/

variable {d : ℕ}

/-- Indices of the cubes that make up a unit cube along the diagonal. -/
private def blk_s (d m a : ℕ) : Finset (Fin d → Fin (4 ^ m)) :=
  {I | ∀ i, (a + 1) * 2 ^ m ≤ (I i : ℕ) ∧ (I i : ℕ) < (a + 2) * 2 ^ m}

private theorem blk_ms {m a : ℕ} {I : Fin d → Fin (4 ^ m)} : I ∈ blk_s d m a ↔
    ∀ i, (a + 1) * 2 ^ m ≤ (I i : ℕ) ∧ (I i : ℕ) < (a + 2) * 2 ^ m := by
  simp [blk_s]

private theorem blk_sC {m a : ℕ} {I : Fin d → Fin (4 ^ m)} (hI : I ∈ blk_s d m a) :
    cube m I ⊆ blk_C d a := by
  intro x hx i
  have h1 := (blk_ms.1 hI i).1
  have h2 := Nat.succ_le_of_lt (blk_ms.1 hI i).2
  have h3 : ((a : ℝ) + 1) * 2 ^ m ≤ ((I i : ℕ) : ℝ) := by exact_mod_cast h1
  have h4 : (((I i : ℕ) : ℝ) + 1) ≤ ((a : ℝ) + 2) * 2 ^ m := by exact_mod_cast h2
  have h5 : (0 : ℝ) < 2 ^ m := by positivity
  exact ⟨((le_div_iff₀ h5).2 h3).trans (hx i).1, (hx i).2.trans_le ((div_le_iff₀ h5).2 h4)⟩

private theorem blk_Cs {m a : ℕ} (hm : a + 2 ≤ 2 ^ m) {x : E d} (hx : x ∈ blk_C d a) :
    ∃ I ∈ blk_s d m a, x ∈ cube m I := by
  have h5 : (0 : ℝ) < 2 ^ m := by positivity
  have h0 : ∀ i, 0 ≤ x i * 2 ^ m := fun i => mul_nonneg ((by positivity : (0 : ℝ) ≤ a + 1).trans
    (hx i).1) h5.le
  have h1 : ∀ i, (a + 1) * 2 ^ m ≤ ⌊x i * 2 ^ m⌋₊ ∧ ⌊x i * 2 ^ m⌋₊ < (a + 2) * 2 ^ m := fun i => by
    refine ⟨Nat.le_floor ?_, (Nat.floor_lt (h0 i)).2 ?_⟩
    · push_cast; exact mul_le_mul_of_nonneg_right (hx i).1 h5.le
    · push_cast; exact mul_lt_mul_of_pos_right (hx i).2 h5
  have h2 : (a + 2) * 2 ^ m ≤ 4 ^ m := (Nat.mul_le_mul_right _ hm).trans_eq (by
    rw [← mul_pow]; norm_num)
  refine ⟨fun i => ⟨⌊x i * 2 ^ m⌋₊, (h1 i).2.trans_le h2⟩, blk_ms.2 h1, fun i => ?_⟩
  exact ⟨(div_le_iff₀ h5).2 (Nat.floor_le (h0 i)), (lt_div_iff₀ h5).2 (Nat.lt_floor_add_one _)⟩

variable {c : E d → E d} {p : ℝ → E d → Measure (E d)}
  {q : E d → E d → ℝ → E d → Measure (E d)}

private theorem trace_block (hd : 0 < d) (K : KD d c p q) {Θ : E d → ℝ}
    (hΘ : ContDiffOn ℝ 2 Θ (orthant d)) (k : ℕ) (hk : 0 < k) : ∃ l₀ : ℝ, ∀ l, l₀ ≤ l →
      ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
        3 / 2 * (1 / l) ^ k ≤ (Mat q Θ l n m ^ k).trace := by
  classical
  obtain ⟨θ, hθ0, hθ⟩ := blk_gau d
  obtain ⟨J, hJ⟩ := exists_nat_ge (3 / (θ / 16) ^ k)
  rw [div_le_iff₀ (by positivity)] at hJ
  set N := J + 2
  have hN : J + 2 ≤ 2 ^ N := Nat.lt_two_pow_self.le
  have hN' : (J : ℝ) + 2 ≤ 2 ^ N := by exact_mod_cast hN
  have h1 : ∀ i, lo d N i ≤ 1 / 2 := fun i =>
    pow_le_of_le_one (by norm_num) (by norm_num) (by simp [N])
  have hαβ : ∀ i, lo d N i < hi d N i := fun i =>
    (h1 i).trans_lt (lt_of_lt_of_le (by linarith [J.cast_nonneg (α := ℝ)]) hN')
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨l₁, hl₁, H1⟩ := blk_angle K hΘ (blk_lod N) hαβ (one_div_pos.2 hk0)
  obtain ⟨l₂, hl₂, H2⟩ := blk_Rlow K hΘ (blk_lod N) hαβ hθ0 hθ (J := J) h1 fun i => hN'
  refine ⟨max l₁ l₂, fun l hl => ⟨N, fun n hn => ⟨N, fun m hm => ?_⟩⟩⟩
  have hl0 : 0 < l := hl₁.trans_le ((le_max_left _ _).trans hl)
  have hJm : ∀ a < J, a + 2 ≤ 2 ^ m := fun a ha =>
    (by lia : a + 2 ≤ J + 2).trans (hN.trans (Nat.pow_le_pow_right two_pos hm))
  have hT := trace_lower (M := Mat q Θ l n m) (M₀ := Mat q Θ l N m) (J := J) hk (blk_nn l N m)
    (blk_Mle K hΘ hl0 hn m) (fun a => blk_s d m a) (fun a b hab => ?_) (one_div_pos.2 hk0)
    (mul_one_div_cancel hk0.ne').le (κ := θ / 16 / l) (by positivity) (fun a g h _ _ => ?_)
    (fun a => ⟨fun I => if I ∈ blk_s d m a then 1 else 0, fun I => ?_, fun I hI => by simp [hI],
      fun h0 => ?_, fun I hI => ?_⟩)
  · refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ (1 / l) ^ k)) zero_le_two).trans
        ((le_of_eq ?_).trans hT))
    · ring
    · rw [div_eq_mul_one_div (θ / 16) l, mul_pow]; ring
  · refine Finset.disjoint_left.2 fun I hIa hIb => hab (Fin.ext ?_)
    have h2 := blk_ms.1 hIa ⟨0, hd⟩
    have h3 := blk_ms.1 hIb ⟨0, hd⟩
    have h4 := Nat.lt_of_mul_lt_mul_right (h2.1.trans_lt h3.2)
    have h5 := Nat.lt_of_mul_lt_mul_right (h3.1.trans_lt h2.2)
    lia
  · rw [blk_bil K hΘ hl0, blk_bil K hΘ hl0, blk_bil K hΘ hl0, blk_bil K hΘ hl0, ← mul_sub,
      ← mul_add, abs_mul, abs_of_pos (by positivity), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact H1 l ((le_max_left _ _).trans hl) _ _ (blk_sm1 _ _ m g) (blk_sm1 _ _ m h)
      ((∑ I, |g I|) + ∑ I, |h I|)
      (fun x => (blk_sb _ _ m g x).trans (le_add_of_nonneg_right (by positivity)))
      (fun x => (blk_sb _ _ m h x).trans (le_add_of_nonneg_left (by positivity)))
  · positivity
  · obtain ⟨I, hI, -⟩ := blk_Cs (hJm a a.2) (x := fun _ : Fin d => (a : ℝ) + 1)
      fun i => ⟨le_rfl, by linarith⟩
    simpa [hI] using congrFun h0 I
  · have hsub' : ∀ I ∈ blk_s d m a, cube m I ⊆ box (lo d N) (hi d N) := fun I hI x hx i _ => by
      have h2 := blk_sC hI hx i
      have h3 : ((a : ℕ) : ℝ) + 1 ≤ J := by exact_mod_cast a.2
      have h4 : (0 : ℝ) ≤ (a : ℕ) := Nat.cast_nonneg _
      exact ⟨by linarith [h1 i, h2.1], h2.2.trans_le (by simp only [hi]; linarith)⟩
    have hsub := hsub' I hI
    set h : (Fin d → Fin (4 ^ m)) → ℝ := fun I => if I ∈ blk_s d m a then 1 else 0
    have hh : ∀ I, 0 ≤ h I := fun I => by simp only [h]; positivity
    have hst0 : ∀ I y, 0 ≤ h I * (cube m I ∩ box (lo d N) (hi d N)).indicator 1 y := fun I y =>
      mul_nonneg (hh I) (indicator_nonneg (fun _ _ => zero_le_one) y)
    have hst : ∀ y ∈ blk_C d a, 1 ≤ blk_st (lo d N) (hi d N) m h y := fun y hy => by
      obtain ⟨I', hI', hy'⟩ := blk_Cs (hJm a a.2) hy
      refine le_trans ?_ (Finset.single_le_sum (fun I _ => hst0 I y) (Finset.mem_univ I'))
      rw [indicator_of_mem (mem_inter hy' (hsub' I' hI' hy'))]
      simp [h, hI']
    obtain ⟨D, hD, hWb⟩ := blk_Wb (β := hi d N) hΘ (blk_lod N)
    have hin := (blk_RI K hΘ (β := hi d N) (blk_lod N) hl0 (g := fun y =>
      blk_W Θ (lo d N) (hi d N) y * blk_st (lo d N) (hi d N) m h y) (G := D * ∑ J, |h J|)
      ((blk_Wm hΘ (blk_lod N)).mul (blk_sm1 _ _ m h)) fun x => by
        rw [abs_mul]
        exact mul_le_mul (hWb x) (blk_sb _ _ m h x) (abs_nonneg _) hD).mono_set hsub
    have hcm : MeasurableSet (cube m I) := by
      simpa [inter_eq_left.2 hsub] using blk_cm m I (lo d N) (hi d N)
    have hv := blk_vol m I
    rw [blk_mv K hΘ hl0, inter_eq_left.2 hsub]
    have h6 := setIntegral_ge_of_const_le_real hcm (fun hv0 => by
      simp [measureReal_def, hv0] at hv) (fun x hx => H2 l ((le_max_right _ _).trans hl) a a.2 x
        (blk_sC hI hx) (blk_st (lo d N) (hi d N) m h) (blk_sm1 _ _ m h)
        (fun y => Finset.sum_nonneg fun I _ => hst0 I y) hst ⟨_, blk_sb _ _ m h⟩) hin
    calc θ / 16 / l * h I = ((2 : ℝ) ^ m) ^ d * (θ / 16 / l * volume.real (cube m I)) := by
          rw [mul_left_comm, hv]; simp [h, hI]
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)

end

section

variable {d : ℕ}

section KDsec

variable {c : E d → E d} {p : ℝ → E d → Measure (E d)}
  {q : E d → E d → ℝ → E d → Measure (E d)}

/-- Otherwise the traces of a power of the discretised resolvents would be too small. -/
private theorem second_eig (hd : 0 < d) (K : KD d c p q) (hS : SG (pX p)) {Θ : E d → ℝ} {c0 C0 : ℝ}
    (hW : Coer c Θ c0 C0) {r : ℝ} {φ : orthant d →ᵇ ℝ} {μ : Measure (orthant d)}
    (hP : Perron (pX p) r φ μ) :
    ∃ v : orthant d →ᵇ ℂ, v ≠ 0 ∧ ∫ y, v y ∂μ = 0 ∧ ∃ κ : ℂ, κ ≠ 0 ∧
      ∀ x, ∫ y, v y ∂pX p 1 x = κ * v x := by
  obtain ⟨k, hk, hB⟩ := hs_bound d
  obtain ⟨l₀, hl₀⟩ := trace_block hd K hW.1 (3 * k) (by lia)
  obtain ⟨l, h1, h2, h3⟩ : ∃ l, l₀ ≤ l ∧ C0 + 1 ≤ l ∧ 0 < l :=
    ⟨max (max l₀ (C0 + 1)) 1, by simp, by simp, by simp⟩
  obtain ⟨B, hB⟩ := hB c p q K Θ c0 C0 hW l h2 h3
  by_cases hno : ∀ (v : orthant d →ᵇ ℂ) (κ : ℂ), κ ≠ 0 → ∫ y, v y ∂μ = 0 →
      (∀ x, Rq (pX p) l v x = κ * v x) → v = 0
  · exfalso
    have hlim : Tendsto (fun δ : ℝ => (1 / l + δ) ^ (3 * k) + δ ^ k * B) (𝓝[>] 0)
        (𝓝 ((1 / l + 0) ^ (3 * k) + 0 ^ k * B)) :=
      ((by fun_prop : Continuous fun δ : ℝ => (1 / l + δ) ^ (3 * k) + δ ^ k * B).tendsto
        0).mono_left nhdsWithin_le_nhds
    have hlt : (1 / l + 0) ^ (3 * k) + 0 ^ k * B < 3 / 2 * (1 / l) ^ (3 * k) := by
      have : 0 < (1 / l) ^ (3 * k) := by positivity
      rw [add_zero, zero_pow hk.ne', zero_mul]
      linarith
    obtain ⟨δ, hδ, hδ0⟩ := ((hlim.eventually_lt_const hlt).and self_mem_nhdsWithin).exists
    have hδ0 : 0 < δ := hδ0
    obtain ⟨n₁, hn₁⟩ := few_eigs K hS hP hW.1 h3 hno hδ0
    obtain ⟨n₂, hn₂⟩ := hl₀ l h1
    obtain ⟨m₁, hm₁⟩ := hn₁ (max n₁ n₂) (le_max_left _ _)
    obtain ⟨m₂, hm₂⟩ := hn₂ (max n₁ n₂) (le_max_right _ _)
    obtain ⟨h4, h5⟩ := hm₁ (max m₁ m₂) (le_max_left _ _)
    exact (hδ.trans_le (hm₂ (max m₁ m₂) (le_max_right _ _))).not_ge
      (trace_upper _ hk (hB _ _) hδ0 h4 (by positivity) h5)
  · push Not at hno
    obtain ⟨v, κ, hκ, hv, hR, hne⟩ := hno
    exact ⟨v, hne, hv, res_eig hS h3 hκ hR⟩

end KDsec

end

section

section PerA

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
  {P : ℝ → S → Measure S}

private theorem per_meas (hS : SG P) (t : ℝ) : Measurable (P t) :=
  hS.meas.comp measurable_prodMk_left

private theorem per_bind (hS : SG P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : S) :
    P (s + t) x = (P s x).bind (P t) := by
  ext A hA
  rw [hS.semi s t hs ht x A hA, Measure.bind_apply hA (per_meas hS t).aemeasurable]

private theorem per_lint (hS : SG P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : S) {f : S → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ y, f y ∂P (s + t) x = ∫⁻ y, ∫⁻ z, f z ∂P t y ∂P s x := by
  rw [per_bind hS hs ht, Measure.lintegral_bind (per_meas hS t).aemeasurable hf.aemeasurable]

/-- Images of bounded measurable functions are continuous. -/
private theorem per_cont (hS : SG P) {t : ℝ} (ht : 0 < t) {h : S → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : 0 < C) (hb : ∀ y, |h y| ≤ C) : Continuous fun x => ∫ y, h y ∂P t x := by
  refine continuous_iff_continuousAt.2 fun x₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hS.equi t ht x₀ (ε / (2 * C)) (by positivity)] with x hx
  have := hx t le_rfl (fun y => h y / C) (hh.div_const C) fun y => by
    rw [abs_div, abs_of_pos hC, div_le_one hC]; exact hb y
  rw [integral_div, integral_div, ← sub_div, abs_div, abs_of_pos hC, div_le_iff₀ hC] at this
  rw [Real.dist_eq]
  refine this.trans_lt ?_
  field_simp
  linarith

/-- Averaging over a period turns a discrete eigenvalue relation into a continuous one. -/
private theorem per_avg {F : ℝ → ℝ≥0∞} {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (hF : ∀ s, 0 ≤ s → F (s + 1) = ENNReal.ofReal r * F s) :
    ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ (-s)) * F (s + t) =
      ENNReal.ofReal (r ^ t) * ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ (-s)) * F s := by
  set H : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (r ^ (-s)) * F s with hH
  have h1 : ∀ s, 0 ≤ s → H (s + 1) = H s := fun s hs => by
    simp only [hH]
    rw [hF s hs, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [neg_add, Real.rpow_add hr, Real.rpow_neg_one]
    field_simp
  have h2 : ∀ (n : ℕ) (s : ℝ), 0 ≤ s → H (s + n) = H s := fun n s hs => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← add_assoc, h1 _ (by positivity), ih]
  have h3 : ∀ s, 0 ≤ s → H s = H (Int.fract s) := fun s hs => by
    rw [← h2 ⌊s⌋₊ (Int.fract s) (Int.fract_nonneg s), natCast_floor_eq_intCast_floor hs,
      Int.fract_add_floor]
  have h4 : ∫⁻ s in Ioc t (t + 1), H (Int.fract s) = ∫⁻ s in Ioc 0 (0 + 1), H (Int.fract s) := by
    refine (isAddFundamentalDomain_Ioc one_pos t).setLIntegral_eq
      (isAddFundamentalDomain_Ioc one_pos 0) _ ?_
    rintro ⟨g, hg⟩ x
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hg
    simp [vadd_eq_add]
  have h5 : ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ (-s)) * F (s + t) =
      ENNReal.ofReal (r ^ t) * ∫⁻ s in Ioc (0 : ℝ) 1, H (s + t) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun s => ?_
    simp only [hH]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr]
    congr 3
    ring
  have h6 : ∫⁻ s in Ioc (0 : ℝ) 1, H (s + t) = ∫⁻ s in Ioc t (t + 1), H s := by
    have := (measurePreserving_add_right volume t).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addRight t).measurableEmbedding H (Ioc t (t + 1))
    rw [← this]
    simp [add_comm t 1]
  rw [h5, h6, setLIntegral_congr_fun measurableSet_Ioc fun s hs => h3 s (ht.trans hs.1.le), h4,
    zero_add, setLIntegral_congr_fun measurableSet_Ioc fun s hs => h3 s hs.1.le]

end PerA

end

section

section PerB

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {P : ℝ → S → Measure S}

private theorem per_wt {r : ℝ} (hr : 0 < r) :
    ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ (-s)) < ⊤ := by
  have h : Continuous fun s : ℝ => r ^ (-s) :=
    Real.continuous_const_rpow hr.ne' |>.comp continuous_neg
  exact (h.integrableOn_Icc.mono_set Ioc_subset_Icc_self).lintegral_lt_top

private theorem per_wtm {r : ℝ} (hr : 0 < r) : Measurable fun s : ℝ => ENNReal.ofReal (r ^ (-s)) :=
  ((Real.continuous_const_rpow hr.ne').comp continuous_neg).measurable.ennreal_ofReal

/-- A discrete eigenfunction gives a common eigenfunction of all kernels. -/
private theorem per_right (hS : SG P) {r : ℝ} (hr : 0 < r) {f : S → ℝ≥0∞} (hf : Measurable f)
    (hb : ∀ x, f x ≤ 1) (he : ∀ x, ∫⁻ y, f y ∂P 1 x = ENNReal.ofReal r * f x)
    {U : Set S} (hU : IsOpen U) (hU' : U.Nonempty) {δ : ℝ≥0∞} (hδ : 0 < δ)
    (hd : ∀ x ∈ U, δ ≤ f x) :
    ∃ φ : S →ᵇ ℝ, (∀ x, 0 < φ x) ∧ ∀ t : ℝ, 0 ≤ t → ∀ x, ∫ y, φ y ∂P t x = r ^ t * φ x := by
  have hm : Measurable fun z : ℝ × S => ENNReal.ofReal (r ^ (-z.1)) * ∫⁻ y, f y ∂P z.1 z.2 :=
    ((per_wtm hr).comp measurable_fst).mul ((Measure.measurable_lintegral hf).comp hS.meas)
  set ψ : S → ℝ≥0∞ := fun x => ∫⁻ s in Ioc (0 : ℝ) 1,
    ENNReal.ofReal (r ^ (-s)) * ∫⁻ y, f y ∂P s x with hψ
  have hψm : Measurable ψ := hm.lintegral_prod_left'
  set C := ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ (-s)) with hC
  have hC' : C < ⊤ := per_wt hr
  have h1 : ∀ x, ψ x ≤ C := fun x => lintegral_mono fun s => by
    refine mul_le_of_le_one_right' ((lintegral_mono hb).trans ?_)
    simpa using hS.mass s x
  have h2 : ∀ t : ℝ, 0 ≤ t → ∀ x, ∫⁻ y, ψ y ∂P t x = ENNReal.ofReal (r ^ t) * ψ x := by
    intro t ht x
    have : IsFiniteMeasure (P t x) := ⟨(hS.mass t x).trans_lt ENNReal.one_lt_top⟩
    have h3 : Measurable (Function.uncurry fun (y : S) (s : ℝ) =>
      ENNReal.ofReal (r ^ (-s)) * ∫⁻ z, f z ∂P s y) := hm.comp measurable_swap
    rw [hψ, ← per_avg hr ht, lintegral_lintegral_swap h3.aemeasurable]
    · refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, add_comm s t,
        per_lint hS ht hs.1.le x hf]
    · intro s hs
      simp only [per_lint hS hs zero_le_one x hf, he]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h3 : ∀ x, 0 < ψ x := fun x => by
    refine (lintegral_pos_iff_support (hm.comp measurable_prodMk_right)).2 ?_
    have : Function.support (fun s : ℝ => ENNReal.ofReal (r ^ (-s)) * ∫⁻ y, f y ∂P s x) ⊇
        Ioc 0 1 := fun s hs => by
      have h4 : δ * P s x U ≤ ∫⁻ y, f y ∂P s x := by
        rw [← setLIntegral_const]
        exact (setLIntegral_mono hf hd).trans (setLIntegral_le_lintegral _ _)
      have h5 := (ENNReal.mul_pos hδ.ne' (hS.irred s hs.1 x U hU hU').ne').trans_le h4
      exact (ENNReal.mul_pos (by simpa using Real.rpow_pos_of_pos hr _) h5.ne').ne'
    refine lt_of_lt_of_le ?_ (measure_mono this)
    simp
  have h4 : ∀ x, ψ x ≠ ⊤ := fun x => ((h1 x).trans_lt hC').ne
  have h5 : ∀ t : ℝ, 0 ≤ t → ∀ x, ∫ y, (ψ y).toReal ∂P t x = r ^ t * (ψ x).toReal := by
    intro t ht x
    rw [integral_toReal hψm.aemeasurable (.of_forall fun y => (h4 y).lt_top), h2 t ht,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have h6 : ∀ x, |(ψ x).toReal| ≤ C.toReal := fun x => by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hC'.ne (h1 x)
  have h7 : Continuous fun x => (ψ x).toReal := by
    have h8 := per_cont hS one_pos hψm.ennreal_toReal (C := C.toReal + 1)
      (by positivity) fun x => (h6 x).trans (by linarith)
    have h9 : (fun x => (ψ x).toReal) = fun x => r⁻¹ * ∫ y, (ψ y).toReal ∂P 1 x := by
      ext x
      rw [h5 1 zero_le_one, Real.rpow_one]
      field_simp
    rw [h9]
    exact h8.const_mul _
  exact ⟨.ofNormedAddCommGroup (fun x => (ψ x).toReal) h7 C.toReal h6,
    fun x => ENNReal.toReal_pos (h3 x).ne' (h4 x), h5⟩

/-- A discrete eigenmeasure gives a common eigenmeasure of all kernels. -/
private theorem per_left [Nonempty S] (hS : SG P) {r : ℝ} (hr : 0 < r) {ν : Measure S}
    [IsProbabilityMeasure ν] (he : ν.bind (P 1) = ENNReal.ofReal r • ν) :
    ∃ μ : Measure S, IsProbabilityMeasure μ ∧ ∀ t : ℝ, 0 ≤ t → ∀ A, MeasurableSet A →
      ∫⁻ x, P t x A ∂μ = ENNReal.ofReal (r ^ t) * μ A := by
  set κ : Measure ℝ := (volume.restrict (Ioc 0 1)).withDensity fun s => ENNReal.ofReal (r ^ (-s))
    with hκ
  have hκf : IsFiniteMeasure κ := isFiniteMeasure_withDensity (per_wt hr).ne
  set m := (κ.prod ν).bind fun z => P z.1 z.2 with hm
  have h1 : ∀ g : S → ℝ≥0∞, Measurable g → ∫⁻ y, g y ∂m =
      ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ (-s)) * ∫⁻ x, ∫⁻ y, g y ∂P s x ∂ν := by
    intro g hg
    have h2 : Measurable fun z : ℝ × S => ∫⁻ y, g y ∂P z.1 z.2 :=
      (Measure.measurable_lintegral hg).comp hS.meas
    rw [hm, Measure.lintegral_bind hS.meas.aemeasurable hg.aemeasurable,
      lintegral_prod _ h2.aemeasurable, hκ, lintegral_withDensity_eq_lintegral_mul _ (per_wtm hr)
      h2.lintegral_prod_right']
    rfl
  have h2 : ∀ A, MeasurableSet A → m A =
      ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ (-s)) * ∫⁻ x, P s x A ∂ν := fun A hA => by
    rw [← lintegral_indicator_one hA, h1 _ (measurable_one.indicator hA)]
    simp only [lintegral_indicator_one hA]
  have h3 : ∀ t : ℝ, 0 ≤ t → ∀ A, MeasurableSet A →
      ∫⁻ x, P t x A ∂m = ENNReal.ofReal (r ^ t) * m A := fun t ht A hA => by
    have h4 : ∀ t, Measurable fun x => P t x A := fun t =>
      (Measure.measurable_coe hA).comp (per_meas hS t)
    rw [h1 _ (h4 t), h2 A hA, ← per_avg hr ht]
    · refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      simp only [hS.semi s t hs.1.le ht _ A hA]
    · intro s hs
      rw [← smul_eq_mul, ← lintegral_smul_measure, ← he,
        Measure.lintegral_bind (per_meas hS 1).aemeasurable (h4 s).aemeasurable]
      simp only [add_comm s 1, hS.semi 1 s zero_le_one hs _ A hA]
  have h4 : m univ ≠ 0 := by
    rw [h2 _ .univ]
    refine ((lintegral_pos_iff_support ((per_wtm hr).mul ((Measure.measurable_coe .univ).comp
      hS.meas).lintegral_prod_right')).2 ?_).ne'
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioc 0 1) fun s hs => ?_)
    · simp
    · refine (ENNReal.mul_pos (by simpa using Real.rpow_pos_of_pos hr _) ?_).ne'
      refine ((lintegral_pos_iff_support ((Measure.measurable_coe .univ).comp
        (per_meas hS s))).2 ?_).ne'
      have : Function.support (fun x => P s x univ) = univ :=
        eq_univ_of_forall fun x => (hS.irred s hs.1 x univ isOpen_univ univ_nonempty).ne'
      rw [Function.comp_def, this]
      simp
  have h5 : m univ ≠ ⊤ := by
    rw [h2 _ .univ]
    refine ne_top_of_le_ne_top (per_wt hr).ne (lintegral_mono fun s =>
      mul_le_of_le_one_right' ((lintegral_mono (hS.mass s)).trans ?_))
    simp
  refine ⟨(m univ)⁻¹ • m, ⟨by
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h4 h5]⟩, fun t ht A hA => ?_⟩
  rw [lintegral_smul_measure, h3 t ht A hA, smul_apply, smul_eq_mul, smul_eq_mul,
    mul_left_comm]

end PerB

end

section

section PerC

variable {S : Type*} [MeasurableSpace S] {P : ℝ → S → Measure S}

/-- Generating series of the powers of `P 1`. -/
private def per_M (P : ℝ → S → Measure S) (z : ℝ≥0) (x : S) : Measure S :=
  Measure.sum fun n : ℕ => (z : ℝ≥0∞) ^ n • P n x

private theorem per_M_univ (z : ℝ≥0) (x : S) :
    per_M P z x univ = ∑' n : ℕ, (z : ℝ≥0∞) ^ n * P n x univ := by
  simp [per_M, Measure.sum_apply _ MeasurableSet.univ]

private theorem per_M_mono {z z' : ℝ≥0} (h : z ≤ z') (x : S) : per_M P z x univ ≤ per_M P z' x
    univ := by
  simp only [per_M_univ]
  gcongr

variable [TopologicalSpace S]

private theorem per_M_meas (hS : SG P) (z : ℝ≥0) : Measurable fun x => per_M P z x univ := by
  simp only [per_M_univ]
  simp only [tsum_eq_iSup_sum]
  exact .iSup fun s => Finset.measurable_fun_sum s fun n _ =>
    ((Measure.measurable_coe .univ).comp (per_meas hS n)).const_mul _

private theorem per_M_left (hS : SG P) (z : ℝ≥0) (x : S) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂per_M P z x = f x + z * ∫⁻ y, ∫⁻ w, f w ∂P 1 y ∂per_M P z x := by
  simp only [per_M, lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul]
  rw [tsum_eq_zero_add' CompleteLattice.summable, ← ENNReal.tsum_mul_left]
  congr 1
  · simp [hS.zero, lintegral_dirac' _ hf]
  · refine tsum_congr fun n => ?_
    rw [Nat.cast_succ, per_lint hS n.cast_nonneg zero_le_one x hf, pow_succ']
    ring

private theorem per_M_right (hS : SG P) (z : ℝ≥0) (x : S) :
    per_M P z x univ = 1 + z * ∫⁻ y, per_M P z y univ ∂P 1 x := by
  have h : ∀ n : ℕ, Measurable fun x => P n x univ := fun n =>
    (Measure.measurable_coe .univ).comp (per_meas hS n)
  simp only [per_M_univ]
  rw [tsum_eq_zero_add' CompleteLattice.summable,
    lintegral_tsum fun n => ((h n).const_mul _).aemeasurable, ← ENNReal.tsum_mul_left]
  congr 1
  · simp [hS.zero]
  · refine tsum_congr fun n => ?_
    rw [Nat.cast_succ, add_comm (n : ℝ), hS.semi 1 n zero_le_one n.cast_nonneg x _ .univ,
      lintegral_const_mul _ (h n), pow_succ']
    ring

/-- Geometric growth of powers applied to a function which `P 1` multiplies by at most `q`. -/
private theorem per_pow_le (hS : SG P) {f : S → ℝ≥0∞} (hf : Measurable f) {q : ℝ≥0}
    (h : ∀ x, ∫⁻ y, f y ∂P 1 x ≤ q * f x) (n : ℕ) (x : S) :
    ∫⁻ y, f y ∂P n x ≤ (q : ℝ≥0∞) ^ n * f x := by
  induction n generalizing x with
  | zero => simp [hS.zero, lintegral_dirac' _ hf]
  | succ n ih =>
    rw [Nat.cast_succ, per_lint hS n.cast_nonneg zero_le_one x hf]
    refine (lintegral_mono h).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, pow_succ', mul_assoc]
    exact mul_le_mul_right (ih x) _

private theorem per_pow_ge (hS : SG P) {f : S → ℝ≥0∞} (hf : Measurable f) {q : ℝ≥0}
    (h : ∀ x, q * f x ≤ ∫⁻ y, f y ∂P 1 x) (n : ℕ) (x : S) :
    (q : ℝ≥0∞) ^ n * f x ≤ ∫⁻ y, f y ∂P n x := by
  induction n generalizing x with
  | zero => simp [hS.zero, lintegral_dirac' _ hf]
  | succ n ih =>
    rw [Nat.cast_succ, per_lint hS n.cast_nonneg zero_le_one x hf]
    refine le_trans ?_ (lintegral_mono h)
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, pow_succ', mul_assoc]
    exact mul_le_mul_right (ih x) _

/-- Boundedness of the generating series is an open condition, with a quantitative margin. -/
private theorem per_open (hS : SG P) {z z' D : ℝ≥0} (hb : ∀ x, per_M P z x univ ≤ D + 1)
    (hz : z' * D < z * (D + 1)) : ∃ C : ℝ≥0, ∀ x, per_M P z' x univ ≤ C := by
  have hz0 : 0 < z := by
    by_contra h
    simp [show z = 0 by simpa using h] at hz
  set q : ℝ≥0 := D / (z * (D + 1)) with hq
  have h1 : ∀ x, ∫⁻ y, per_M P z y univ ∂P 1 x ≤ q * per_M P z x univ := fun x => by
    have h2 := per_M_right hS z x
    set u := per_M P z x univ
    set v := ∫⁻ y, per_M P z y univ ∂P 1 x
    have hu : u ≠ ⊤ := ne_top_of_le_ne_top (by simp) (hb x)
    have h3 : (z * (D + 1) : ℝ≥0∞) * v + u ≤ D * u + u := by
      calc (z * (D + 1) : ℝ≥0∞) * v + u ≤ z * (D + 1) * v + (D + 1) := by gcongr; exact hb x
        _ = (D + 1) * (1 + z * v) := by ring
        _ = D * u + u := by rw [← h2]; ring
    have h4 := (ENNReal.add_le_add_iff_right hu).1 h3
    have h5 : (q : ℝ≥0∞) = D / (z * (D + 1)) := by
      rw [hq, ENNReal.coe_div (by positivity)]; push_cast; rfl
    have h6 : (z * (D + 1) : ℝ≥0∞) ≠ 0 := by
      have : (z * (D + 1) : ℝ≥0) ≠ 0 := by positivity
      exact_mod_cast this
    rw [h5, ← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (.inl h6)
      (.inl (by finiteness)), mul_comm v]
    exact h4
  have h2 : z' * q < 1 := by
    rw [hq, ← mul_div_assoc, div_lt_one (by positivity)]
    exact hz
  refine ⟨(D + 1) * (1 - z' * q)⁻¹, fun x => ?_⟩
  have h3 : ∀ n : ℕ, P n x univ ≤ (q : ℝ≥0∞) ^ n * (D + 1) := fun n => by
    refine le_trans ?_ ((per_pow_le hS (per_M_meas hS z) h1 n x).trans
      (mul_le_mul_right (hb x) _))
    rw [← lintegral_one]
    exact lintegral_mono fun y => by rw [per_M_right hS]; exact le_self_add
  rw [per_M_univ]
  calc ∑' n : ℕ, (z' : ℝ≥0∞) ^ n * P n x univ
      ≤ ∑' n : ℕ, (D + 1) * ((z' * q : ℝ≥0) : ℝ≥0∞) ^ n := by
        refine tsum_le_tsum fun n : ℕ => (mul_le_mul_right (h3 n) _).trans_eq ?_
        push_cast
        ring
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      push_cast [ENNReal.coe_inv (tsub_pos_of_lt h2).ne']
      rfl

end PerC

section PerD

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [T2Space S]
  [LocallyCompactSpace S] {P : ℝ → S → Measure S}

/-- The masses decay at most geometrically. -/
private theorem per_low [Nonempty S] (hS : SG P) : ∃ (c : ℝ≥0) (x : S), 0 < c ∧
    ∀ n : ℕ, (c : ℝ≥0∞) ^ n ≤ P n x univ := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  obtain ⟨K, hK, hK'⟩ := exists_compact_mem_nhds x₀
  have hx := mem_interior_iff_mem_nhds.2 hK'
  have hm := hK.isClosed.measurableSet
  have hf : ∀ x, IsFiniteMeasure (P 1 x) := fun x =>
    ⟨(hS.mass 1 x).trans_lt ENNReal.one_lt_top⟩
  have hc : Continuous fun x => (P 1 x).real K := by
    have := per_cont hS one_pos (h := K.indicator 1) (measurable_one.indicator hm) one_pos
      fun y => by by_cases hy : y ∈ K <;> simp [hy]
    simpa only [integral_indicator_one hm] using this
  obtain ⟨y, hy, hy'⟩ := hK.exists_isMinOn ⟨x₀, interior_subset hx⟩ hc.continuousOn
  have hp : 0 < (P 1 y).real K := ENNReal.toReal_pos
    ((hS.irred 1 one_pos y _ isOpen_interior ⟨x₀, hx⟩).trans_le
      (measure_mono interior_subset)).ne' (measure_ne_top _ _)
  refine ⟨(P 1 y K).toNNReal, x₀, hp, fun n => ?_⟩
  have h1 := per_pow_ge hS (measurable_one.indicator hm) (f := K.indicator 1)
    (q := (P 1 y K).toNNReal) (fun x => ?_) n x₀
  · rw [indicator_of_mem (interior_subset hx), lintegral_indicator_one hm] at h1
    simpa using h1.trans (measure_mono (subset_univ K))
  · rw [lintegral_indicator_one hm]
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK, Pi.one_apply, mul_one,
        ENNReal.coe_toNNReal (measure_ne_top _ _)]
      exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 (hy' hxK)
    · simp [hxK]

/-- The critical parameter of the generating series. -/
private theorem per_crit [Nonempty S] (hS : SG P) : ∃ Z : ℝ≥0, 0 < Z ∧
    (∀ z < Z, ∃ C : ℝ≥0, ∀ x, per_M P z x univ ≤ C) ∧
    ∀ D : ℝ≥0, ∃ z₀ < Z, ∀ z, z₀ < z → ¬∀ x, per_M P z x univ ≤ D + 1 := by
  set A : Set ℝ≥0 := {z | ∃ C : ℝ≥0, ∀ x, per_M P z x univ ≤ C} with hA
  have h1 : (1 / 2 : ℝ≥0) ∈ A := by
    refine ⟨2, fun x => ?_⟩
    rw [per_M_univ]
    refine (tsum_le_tsum fun n : ℕ => mul_le_of_le_one_right' (hS.mass n x)).trans ?_
    rw [ENNReal.tsum_geometric]
    simp
  have h2 : BddAbove A := by
    obtain ⟨c, x, hc, hx⟩ := per_low hS
    refine ⟨c⁻¹, fun z ⟨C, hC⟩ => ?_⟩
    by_contra h
    rw [not_le, inv_lt_iff_one_lt_mul₀ hc] at h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h
    have h3 : ((z * c : ℝ≥0) : ℝ≥0∞) ^ n ≤ C := by
      refine le_trans ?_ ((le_tsum _ n).trans ((per_M_univ z x).symm.trans_le (hC x)))
      push_cast
      rw [mul_pow]
      exact mul_le_mul_right (hx n) _
    exact absurd hn (not_lt.2 (by exact_mod_cast h3))
  have h3 : 0 < sSup A := lt_of_lt_of_le (by norm_num) (le_csSup h2 h1)
  refine ⟨sSup A, h3, fun z hz => ?_, fun D => ?_⟩
  · obtain ⟨a, ⟨C, hC⟩, ha⟩ := exists_lt_of_lt_csSup ⟨_, h1⟩ hz
    exact ⟨C, fun x => (per_M_mono ha.le x).trans (hC x)⟩
  · refine ⟨sSup A * D / (D + 1), ?_, fun z hz hb => ?_⟩
    · rw [div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left (lt_add_one D) h3
    · rw [div_lt_iff₀ (by positivity)] at hz
      have h4 : ∀ᶠ z' in 𝓝[>] sSup A, z' * D < z * (D + 1) :=
        ((continuous_mul_const D).tendsto _).mono_left nhdsWithin_le_nhds |>.eventually_lt_const hz
      obtain ⟨z', h5, h6⟩ := (h4.and self_mem_nhdsWithin).exists
      exact absurd (le_csSup h2 (per_open hS hb h5)) (not_le.2 h6)

end PerD

end

section

section PerE

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [T2Space S]
  [LocallyCompactSpace S] [SecondCountableTopology S] {P : ℝ → S → Measure S}

/-- Eigenfunction of `P 1`, as a limit of normalised generating series. -/
private theorem per_fun [Nonempty S] (hS : SG P) {Z : ℝ≥0} (hZ : 0 < Z)
    (h1 : ∀ z < Z, ∃ C : ℝ≥0, ∀ x, per_M P z x univ ≤ C)
    (h2 : ∀ D : ℝ≥0, ∃ z₀ < Z, ∀ z, z₀ < z → ¬∀ x, per_M P z x univ ≤ D + 1) :
    ∃ G : S → ℝ, Continuous G ∧ (∀ x, 0 ≤ G x) ∧ (∀ x, G x ≤ 1) ∧ (∃ x, 1 / 4 < G x) ∧
      ∀ x, ∫ y, G y ∂P 1 x = (Z : ℝ)⁻¹ * G x := by
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto' hZ
  have hf : ∀ x, IsFiniteMeasure (P 1 x) := fun x =>
    ⟨(hS.mass 1 x).trans_lt ENNReal.one_lt_top⟩
  set s : ℕ → ℝ≥0∞ := fun j => ⨆ x, per_M P (u j) x univ with hs
  have hs1 : ∀ j x, per_M P (u j) x univ ≤ s j := fun j x =>
    le_iSup (fun x => per_M P (u j) x univ) x
  have hst : ∀ j, s j ≠ ⊤ := fun j => by
    obtain ⟨C, hC⟩ := h1 _ (hu j).2
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (iSup_le hC)
  have hs0 : ∀ j, 1 ≤ s j := fun j =>
    (le_self_add.trans_eq (per_M_right hS (u j) (Classical.arbitrary S)).symm).trans (hs1 j _)
  have hsl : Tendsto s atTop (𝓝 ⊤) := ENNReal.tendsto_nhds_top fun n => by
    obtain ⟨z₀, hz₀, hz⟩ := h2 n
    filter_upwards [hlim.eventually_const_lt hz₀] with j hj
    by_contra h
    exact hz _ hj fun x => ((hs1 j x).trans (not_lt.1 h)).trans (by simp)
  have hσ : ∀ j, 0 < (s j).toReal := fun j =>
    ENNReal.toReal_pos (one_pos.trans_le (hs0 j)).ne' (hst j)
  have hσl : Tendsto (fun j => (s j).toReal⁻¹) atTop (𝓝 0) := by
    have h3 := hsl.inv
    rw [ENNReal.inv_top] at h3
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
  set W : ℕ → S → ℝ := fun j x => (per_M P (u j) x univ).toReal / (s j).toReal with hW
  have hWm : ∀ j, Measurable (W j) := fun j => (per_M_meas hS (u j)).ennreal_toReal.div_const _
  have hW0 : ∀ j x, 0 ≤ W j x := fun j x => by positivity
  have hW1 : ∀ j x, W j x ≤ 1 := fun j x =>
    (div_le_one (hσ j)).2 (ENNReal.toReal_mono (hst j) (hs1 j x))
  have hWe : ∀ j x, W j x = (s j).toReal⁻¹ + u j * ∫ y, W j y ∂P 1 x := fun j x => by
    have h3 := fun x => ne_top_of_le_ne_top (hst j) (hs1 j x)
    have h4 : ∫⁻ y, per_M P (u j) y univ ∂P 1 x ≠ ⊤ := by
      refine ne_top_of_le_ne_top (hst j) ((lintegral_mono (hs1 j)).trans ?_)
      rw [lintegral_const]
      exact mul_le_of_le_one_right' (hS.mass 1 x)
    simp only [hW]
    rw [integral_div, integral_toReal (per_M_meas hS _).aemeasurable
      (.of_forall fun y => (h3 y).lt_top), per_M_right hS (u j) x,
      ENNReal.toReal_add ENNReal.one_ne_top (by finiteness), ENNReal.toReal_mul]
    simp only [ENNReal.toReal_one, ENNReal.coe_toReal]
    ring
  have hWs : ∀ j, ∃ x, 1 / 2 < W j x := fun j => by
    obtain ⟨x, hx⟩ := lt_iSup_iff.1 (ENNReal.half_lt_self (one_pos.trans_le (hs0 j)).ne' (hst j))
    refine ⟨x, ?_⟩
    rw [hW, lt_div_iff₀ (hσ j)]
    have := (ENNReal.toReal_lt_toReal (by finiteness [hst j])
      (ne_top_of_le_ne_top (hst j) (hs1 j x))).2 hx
    rw [ENNReal.toReal_div] at this
    simpa [div_eq_inv_mul] using this
  obtain ⟨τ, g, hτ, hg⟩ := precompact hS one_pos (f := fun j x => (W j x : ℂ))
    (fun j => Complex.measurable_ofReal.comp (hWm j))
    fun j x => by simpa [abs_of_nonneg (hW0 j x)] using hW1 j x
  simp only [integral_complex_ofReal] at hg
  have hτ' := hτ.tendsto_atTop
  have hI : ∀ x, Tendsto (fun n => ∫ y, W (τ n) y ∂P 1 x) atTop (𝓝 (g x).re) := fun x => by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp (hg.tendsto_at x)
  have hG : ∀ x, Tendsto (fun n => W (τ n) x) atTop (𝓝 (Z * (g x).re)) := fun x => by
    simp only [hWe (τ _) x]
    simpa using (hσl.comp hτ').add (((NNReal.tendsto_coe.2 hlim).comp hτ').mul (hI x))
  refine ⟨fun x => Z * (g x).re, by fun_prop, fun x => ge_of_tendsto' (hG x) fun n => hW0 _ x,
    fun x => le_of_tendsto' (hG x) fun n => hW1 _ x, ?_, fun x => ?_⟩
  · obtain ⟨n, h3, h4⟩ := ((Metric.tendstoUniformly_iff.1 hg (1 / (8 * Z)) (by positivity)).and
      ((hσl.comp hτ').eventually_lt_const (show (0 : ℝ) < 1 / 8 by norm_num))).exists
    obtain ⟨x, hx⟩ := hWs (τ n)
    refine ⟨x, ?_⟩
    have h5 := (Complex.abs_re_le_norm _).trans_lt ((dist_eq_norm _ _).symm.trans_lt (h3 x))
    rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h5
    rw [hWe] at hx
    have h6 : 0 ≤ ∫ y, W (τ n) y ∂P 1 x := integral_nonneg (hW0 _)
    have h7 : (u (τ n) : ℝ) * ∫ y, W (τ n) y ∂P 1 x ≤ Z * ∫ y, W (τ n) y ∂P 1 x :=
      mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hu _).2.le) h6
    have h8 : (Z : ℝ) * ∫ y, W (τ n) y ∂P 1 x ≤ Z * ((g x).re + 1 / (8 * Z)) :=
      mul_le_mul_of_nonneg_left (by linarith [h5.1]) Z.2
    have h9 : (Z : ℝ) * ((g x).re + 1 / (8 * Z)) = Z * (g x).re + 1 / 8 := by
      have : (Z : ℝ) ≠ 0 := by positivity
      field_simp
    simp only [Function.comp_apply] at h4
    linarith
  · have h3 : Tendsto (fun n => ∫ y, W (τ n) y ∂P 1 x) atTop (𝓝 (∫ y, Z * (g y).re ∂P 1 x)) :=
      tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => (hWm _).aestronglyMeasurable) (integrable_const _)
        (fun n => .of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hW0 _ _)]; exact hW1 _ _)
        (.of_forall hG)
    rw [tendsto_nhds_unique h3 (hI x)]
    have : (Z : ℝ) ≠ 0 := by positivity
    field_simp

end PerE

end

section

section PerF

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [T2Space S]
  [LocallyCompactSpace S] [SecondCountableTopology S] {P : ℝ → S → Measure S}

/-- Eigenmeasure of `P 1`, as a limit of normalised generating series. -/
private theorem per_mea (hS : SG P) {Z : ℝ≥0} (hZ : 0 < Z)
    (h1 : ∀ z < Z, ∃ C : ℝ≥0, ∀ x, per_M P z x univ ≤ C) {f : S → ℝ≥0∞} (hf : Measurable f)
    (hf1 : ∀ x, f x ≤ 1) (he : ∀ x, ∫⁻ y, f y ∂P 1 x = (Z⁻¹ : ℝ≥0) * f x) {x₀ : S}
    (h0 : f x₀ ≠ 0) :
    ∃ ν : Measure S, IsProbabilityMeasure ν ∧ ν.bind (P 1) = ((Z⁻¹ : ℝ≥0) : ℝ≥0∞) • ν := by
  have : TopologicalSpace.MetrizableSpace S :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable S
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto' hZ
  have hu' : Tendsto (fun j => (u j : ℝ≥0∞)) atTop (𝓝 Z) := ENNReal.tendsto_coe.2 hlim
  have hP := per_meas hS 1
  set a : ℕ → ℝ≥0∞ := fun j => per_M P (u j) x₀ univ with ha
  have ha1 : ∀ j, 1 ≤ a j := fun j => le_self_add.trans_eq (per_M_right hS (u j) x₀).symm
  have hat : ∀ j, a j ≠ ⊤ := fun j => by
    obtain ⟨C, hC⟩ := h1 _ (hu j).2
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hC x₀)
  have ha0 : ∀ j, a j ≠ 0 := fun j => (one_pos.trans_le (ha1 j)).ne'
  have hal : Tendsto (fun j => (a j)⁻¹) atTop (𝓝 0) := by
    have h2 : ∀ j, f x₀ * (1 - (u j : ℝ≥0∞) * (Z⁻¹ : ℝ≥0))⁻¹ ≤ a j := fun j => by
      simp only [ha]
      rw [ per_M_univ, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun n : ℕ => ?_
      have h3 := per_pow_ge hS hf (fun x => (he x).ge) n x₀
      calc f x₀ * (u j * (Z⁻¹ : ℝ≥0) : ℝ≥0∞) ^ n
          = (u j : ℝ≥0∞) ^ n * (((Z⁻¹ : ℝ≥0) : ℝ≥0∞) ^ n * f x₀) := by ring
        _ ≤ _ := by
          refine mul_le_mul_right (h3.trans ((lintegral_mono hf1).trans ?_)) _
          simp
    have h3 : Tendsto (fun j => f x₀ * (1 - (u j : ℝ≥0∞) * (Z⁻¹ : ℝ≥0))⁻¹) atTop (𝓝 ⊤) := by
      have h4 : (Z : ℝ≥0∞) * (Z⁻¹ : ℝ≥0) = 1 := by
        rw [← ENNReal.coe_mul, mul_inv_cancel₀ hZ.ne', ENNReal.coe_one]
      have h5 := (ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞)))
        (ENNReal.Tendsto.mul_const hu' (.inr (ENNReal.coe_ne_top (r := Z⁻¹))))
        (.inl ENNReal.one_ne_top)).inv
      rw [h4, tsub_self, ENNReal.inv_zero] at h5
      have h6 := ENNReal.Tendsto.const_mul (a := f x₀) h5 (.inl ENNReal.top_ne_zero)
      rwa [ENNReal.mul_top h0] at h6
    simpa using (tendsto_nhds_top_mono' h3 h2).inv
  set m : ℕ → ProbabilityMeasure S := fun j => ⟨(a j)⁻¹ • per_M P (u j) x₀, ⟨by
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (ha0 j) (hat j)]⟩⟩ with hm
  have hmi : ∀ j (g : S → ℝ≥0∞), Measurable g → ∫⁻ y, g y ∂(m j : Measure S) =
      (a j)⁻¹ * g x₀ + u j * ∫⁻ y, ∫⁻ w, g w ∂P 1 y ∂(m j : Measure S) := fun j g hg => by
    simp only [hm, ProbabilityMeasure.coe_mk, lintegral_smul_measure, smul_eq_mul]
    rw [per_M_left hS _ _ hg]
    ring
  have hK : IsCompact (closure (range m)) := by
    refine isCompact_closure_of_isTightMeasureSet
      (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε => ?_)
    obtain ⟨δ, hδ, hδ'⟩ := ENNReal.exists_nnreal_pos_mul_lt (ENNReal.coe_ne_top (r := Z)) hε.ne'
    obtain ⟨K, hK, hK'⟩ := hS.tight 1 one_pos δ hδ
    refine ⟨insert x₀ K, hK.insert x₀, ?_⟩
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    have h2 := (hK.insert x₀).isClosed.measurableSet.compl
    rw [← lintegral_indicator_one h2, hmi j _ (measurable_one.indicator h2)]
    simp only [lintegral_indicator_one h2]
    rw [indicator_of_notMem (by simp), mul_zero, zero_add]
    calc (u j : ℝ≥0∞) * ∫⁻ y, P 1 y (insert x₀ K)ᶜ ∂(m j : Measure S)
        ≤ Z * ∫⁻ y, δ ∂(m j : Measure S) := by
          gcongr with y
          · exact (hu j).2.le
          · refine (measure_mono (compl_subset_compl.2 (subset_insert _ _))).trans ?_
            simpa using hK' y
      _ ≤ ε := by
          rw [lintegral_const, measure_univ, mul_one, mul_comm]
          exact hδ'.le
  obtain ⟨ν, -, hν⟩ := hK.ultrafilter_le_nhds' ((hyperfilter ℕ).map m)
    (Ultrafilter.mem_map.2 (Filter.univ_mem' fun j => subset_closure (mem_range_self j)))
  have hν' : Tendsto m (hyperfilter ℕ) (𝓝 ν) := hν
  have hle : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto] at hν'
  refine ⟨ν, inferInstance, ?_⟩
  have key : (ν : Measure S) = (Z : ℝ≥0∞) • (ν : Measure S).bind (P 1) := by
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun g => ?_
    have hgm : Measurable fun y => (g y : ℝ≥0∞) := g.continuous.measurable.coe_nnreal_ennreal
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y, |(g y : ℝ)| ≤ C := ⟨nndist g 0, fun y => by
      rw [NNReal.abs_eq]
      exact_mod_cast BoundedContinuousFunction.NNReal.upper_bound g y⟩
    have hfin : ∀ x, IsFiniteMeasure (P 1 x) := fun x =>
      ⟨(hS.mass 1 x).trans_lt ENNReal.one_lt_top⟩
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x₀)
    set h : S →ᵇ ℝ := .ofNormedAddCommGroup (fun x => ∫ y, (g y : ℝ) ∂P 1 x)
      (per_cont hS one_pos g.continuous.measurable.coe_nnreal_real (C := C + 1) (by positivity)
        fun y => (hC y).trans (by linarith)) C fun x => by
        refine (norm_integral_le_of_norm_le_const (.of_forall hC)).trans
          (mul_le_of_le_one_right hC0 ?_)
        exact ENNReal.toReal_mono ENNReal.one_ne_top (hS.mass 1 x) with hh
    have h2 : ∀ x, (h.nnrealPart x : ℝ≥0∞) = ∫⁻ y, g y ∂P 1 x := fun x => by
      change ENNReal.ofReal (∫ y, (g y : ℝ) ∂P 1 x) = _
      rw [ofReal_integral_eq_lintegral_ofReal
        (.of_bound g.continuous.measurable.coe_nnreal_real.aestronglyMeasurable C
          (.of_forall hC)) (.of_forall fun y => (g y).2)]
      simp
    have h3 := hν' h.nnrealPart
    simp only [h2] at h3
    have h4 := (ENNReal.Tendsto.mul_const (hal.mono_left hle)
      (.inr (ENNReal.coe_ne_top (r := g x₀)))).add
      (ENNReal.Tendsto.mul (hu'.mono_left hle) (.inl (by simpa using hZ.ne')) h3
        (.inr ENNReal.coe_ne_top))
    simp only [← hmi _ _ hgm] at h4
    rw [lintegral_smul_measure, Measure.lintegral_bind hP.aemeasurable hgm.aemeasurable,
      tendsto_nhds_unique (hν' g) h4]
    simp
  conv_rhs => rw [key]
  rw [smul_smul, ← ENNReal.coe_mul, inv_mul_cancel₀ hZ.ne', ENNReal.coe_one, one_smul]

private theorem perron [Nonempty S] (hS : SG P) : ∃ (r : ℝ) (φ : S →ᵇ ℝ) (μ : Measure S),
    Perron P r φ μ := by
  obtain ⟨Z, hZ, h1, h2⟩ := per_crit hS
  obtain ⟨G, hG, hG0, hG1, ⟨x₀, hx₀⟩, he⟩ := per_fun hS hZ h1 h2
  have hf : Measurable fun x => ENNReal.ofReal (G x) := hG.measurable.ennreal_ofReal
  have hr : (0 : ℝ) < (Z⁻¹ : ℝ≥0) := by positivity
  have hrc : ENNReal.ofReal (Z⁻¹ : ℝ≥0) = ((Z⁻¹ : ℝ≥0) : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  have he' : ∀ x, ∫⁻ y, ENNReal.ofReal (G y) ∂P 1 x =
      ENNReal.ofReal (Z⁻¹ : ℝ≥0) * ENNReal.ofReal (G x) := fun x => by
    have : IsFiniteMeasure (P 1 x) := ⟨(hS.mass 1 x).trans_lt ENNReal.one_lt_top⟩
    rw [← ENNReal.ofReal_mul hr.le, NNReal.coe_inv, ← he x, ofReal_integral_eq_lintegral_ofReal
      (.of_bound hG.aestronglyMeasurable 1 (.of_forall fun y => by
        simpa [abs_of_nonneg (hG0 y)] using hG1 y)) (.of_forall hG0)]
  have hf1 : ∀ x, ENNReal.ofReal (G x) ≤ 1 := fun x => ENNReal.ofReal_le_one.2 (hG1 x)
  obtain ⟨φ, h3, h4⟩ := per_right hS hr hf hf1 he' (hG.isOpen_preimage _ isOpen_Ioi) ⟨x₀, hx₀⟩
    (δ := ENNReal.ofReal (1 / 4)) (by simp) fun x hx => ENNReal.ofReal_le_ofReal (le_of_lt hx)
  obtain ⟨ν, _, hν'⟩ := per_mea hS hZ h1 hf hf1 (by simpa only [hrc] using he') (x₀ := x₀)
    (by simpa using (by linarith : 0 < G x₀))
  obtain ⟨μ, h5, h6⟩ := per_left hS hr (by rwa [hrc])
  exact ⟨_, φ, μ, hr, h3, h5, h4, h6⟩

end PerF

end

section

/-! Spectral gap, part 1: the operators of an abstract semigroup on `S →ᵇ ℂ`. -/

variable {d : ℕ}

section GapAux

open ProbabilityTheory

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {P : ℝ → S → Measure S}

/-- All kernels of the semigroup as one kernel. -/
private def gap_K (hS : SG P) : Kernel (ℝ × S) S := ⟨fun z => P z.1 z.2, hS.meas⟩

/-- The kernel at time `t`. -/
private def gap_Kt (hS : SG P) (t : ℝ) : Kernel S S :=
  ⟨P t, hS.meas.comp measurable_prodMk_left⟩

private theorem gap_K_fin (hS : SG P) : IsFiniteKernel (gap_K hS) :=
  ⟨1, ENNReal.one_lt_top, fun z => hS.mass z.1 z.2⟩

private theorem gap_Kt_fin (hS : SG P) (t : ℝ) : IsFiniteKernel (gap_Kt hS t) :=
  ⟨1, ENNReal.one_lt_top, hS.mass t⟩

private theorem gap_fin (hS : SG P) (t : ℝ) (x : S) : IsFiniteMeasure (P t x) :=
  ⟨(hS.mass t x).trans_lt ENNReal.one_lt_top⟩

private theorem gap_bd (hS : SG P) (t : ℝ) (x : S) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : S → F} {C : ℝ} (hf : ∀ y, ‖f y‖ ≤ C) :
    ‖∫ y, f y ∂P t x‖ ≤ C := by
  have := gap_fin hS t x
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ hf)).trans ?_
  exact mul_le_of_le_one_right ((norm_nonneg _).trans (hf x))
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hS.mass t x))

private theorem gap_bind (hS : SG P) {t : ℝ} {ν ν' : Measure S} [IsFiniteMeasure ν]
    [IsFiniteMeasure ν'] (h : ∀ A, MeasurableSet A → ν' A = ∫⁻ y, P t y A ∂ν)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : S → F} {C : ℝ}
    (hf : StronglyMeasurable f) (hb : ∀ y, ‖f y‖ ≤ C) :
    ∫ y, f y ∂ν' = ∫ y, ∫ z, f z ∂P t y ∂ν := by
  have := gap_Kt_fin hS t
  have e : ν' = (gap_Kt hS t ∘ₖ Kernel.const Unit ν) () := by
    ext A hA
    rw [h A hA, Kernel.comp_apply' _ _ _ hA]
    rfl
  have hi : Integrable f ν' := .of_bound hf.aestronglyMeasurable C (ae_of_all _ hb)
  rw [e] at hi ⊢
  exact Kernel.integral_comp hi

private theorem gap_comp (hS : SG P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : S)
    {f : S → ℂ} {C : ℝ} (hf : StronglyMeasurable f) (hb : ∀ y, ‖f y‖ ≤ C) :
    ∫ y, f y ∂P (s + t) x = ∫ y, ∫ z, f z ∂P t y ∂P s x := by
  have := gap_fin hS s x
  have := gap_fin hS (s + t) x
  exact gap_bind hS (hS.semi s t hs ht x) hf hb

private theorem gap_mu (hS : SG P) {r : ℝ} {φ : S →ᵇ ℝ} {μ : Measure S} (hP : Perron P r φ μ)
    {t : ℝ} (ht : 0 ≤ t) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : S → F}
    {C : ℝ} (hf : StronglyMeasurable f) (hb : ∀ y, ‖f y‖ ≤ C) :
    ∫ x, ∫ y, f y ∂P t x ∂μ = r ^ t • ∫ y, f y ∂μ := by
  have := hP.prob
  have : IsFiniteMeasure (ENNReal.ofReal (r ^ t) • μ) := μ.smul_finite ENNReal.ofReal_ne_top
  rw [← gap_bind hS (ν' := ENNReal.ofReal (r ^ t) • μ)
    (fun A hA => (hP.left t ht A hA).symm) hf hb, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hP.r_pos.le t)]

variable [BorelSpace S] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]

private theorem gap_c (hS : SG P) {t : ℝ} (ht : 0 < t) {f : S → ℂ} {C : ℝ} (hf : Measurable f)
    (hb : ∀ y, ‖f y‖ ≤ C) : ∃ g : S →ᵇ ℂ, ∀ x, g x = ∫ y, f y ∂P t x := by
  have hD : (0 : ℝ) < |C| + 1 := by positivity
  have hD' : ((|C| + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  obtain ⟨s, g, -, h⟩ := precompact hS ht (f := fun _ x => ((|C| + 1 : ℝ) : ℂ)⁻¹ * f x)
    (fun _ => hf.const_mul _) fun _ x => by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hD.le,
        inv_mul_le_iff₀ hD, mul_one]
      linarith [hb x, le_abs_self C]
  refine ⟨((|C| + 1 : ℝ) : ℂ) • g, fun x => ?_⟩
  have e := tendsto_nhds_unique (h.tendsto_at x) tendsto_const_nhds
  rw [smul_apply, e, integral_const_mul, smul_eq_mul,
    mul_inv_cancel_left₀ hD']

/-- The semigroup of operators. -/
private theorem gap_A (hS : SG P) : ∃ A : ℝ → (S →ᵇ ℂ) →L[ℂ] (S →ᵇ ℂ),
    (∀ t, 0 ≤ t → ∀ f x, A t f x = ∫ y, f y ∂P t x) ∧ ∀ t, 0 ≤ t → ∀ f, ‖A t f‖ ≤ ‖f‖ := by
  have h (t : ℝ) (ht : 0 ≤ t) (f : S →ᵇ ℂ) : ∃ g : S →ᵇ ℂ, ∀ x, g x = ∫ y, f y ∂P t x := by
    rcases ht.eq_or_lt with rfl | ht
    · exact ⟨f, fun x => by simp [hS.zero]⟩
    · exact gap_c hS ht f.continuous.measurable f.norm_coe_le_norm
  choose! g hg using h
  have hn (t : ℝ) (ht : 0 ≤ t) (f : S →ᵇ ℂ) : ‖g t f‖ ≤ ‖f‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x => by
      rw [hg t ht]
      exact gap_bd hS t x f.norm_coe_le_norm
  have hi (t : ℝ) (f : S →ᵇ ℂ) (x : S) : Integrable f (P t x) :=
    have := gap_fin hS t x
    f.integrable _
  let L (t : ℝ) (ht : 0 ≤ t) : (S →ᵇ ℂ) →ₗ[ℂ] (S →ᵇ ℂ) :=
    { toFun := g t
      map_add' := fun f f' => by
        ext x
        simp [hg t ht, integral_add (hi t f x) (hi t f' x)]
      map_smul' := fun c f => by
        ext x
        simp [hg t ht, integral_const_mul] }
  refine ⟨fun t => if ht : 0 ≤ t then (L t ht).mkContinuous 1 fun f => by
    simpa using! hn t ht f else 0, fun t ht f x => ?_, fun t ht f => ?_⟩
  · simpa [ht, L] using hg t ht f x
  · simpa [ht, L] using hn t ht f

/-- The operator at time one is compact. -/
private theorem gap_cpt (hS : SG P) {T : (S →ᵇ ℂ) →L[ℂ] (S →ᵇ ℂ)}
    (hT : ∀ f x, T f x = ∫ y, f y ∂P 1 x) : IsCompactOperator T := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (T : (S →ᵇ ℂ) →ₗ[ℂ] (S →ᵇ ℂ)) one_pos).2 ?_
  refine IsSeqCompact.isCompact fun y hy => ?_
  choose z hz hyz using fun n : ℕ =>
    Metric.mem_closure_iff.1 (hy n) (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose f hf hfz using hz
  obtain ⟨s, g, hs, h⟩ := precompact hS one_pos (f := fun n => f n)
    (fun n => (f n).continuous.measurable) fun n x =>
      ((f n).norm_coe_le_norm x).trans (by simpa using hf n)
  have hg : Tendsto (fun n => z (s n)) atTop (𝓝 g) := by
    rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly]
    convert h using 3 with n x
    rw [← hfz]
    exact hT _ x
  have hy' : Tendsto (fun n => y (s n)) atTop (𝓝 g) :=
    hg.congr_dist <| squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm _ _).trans_le (hyz (s n)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hs.tendsto_atTop)
  exact ⟨g, isClosed_closure.mem_of_tendsto hy' (Eventually.of_forall fun n => hy _), s, hs, hy'⟩

end GapAux

end

section

/-! Spectral gap, part 2: the spectral radius on the kernel of the eigenprobability. -/

variable {d : ℕ}

section GapAux

open ProbabilityTheory
open scoped ComplexConjugate

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {P : ℝ → S → Measure S}
  {r : ℝ} {φ : S →ᵇ ℝ} {μ : Measure S}

private theorem gap_supp [OpensMeasurableSpace S] (hS : SG P) (hP : Perron P r φ μ) :
    μ.IsOpenPosMeasure := by
  have := hP.prob
  refine ⟨fun U hU hn h0 => ?_⟩
  have h := hP.left 1 zero_le_one U hU.measurableSet
  rw [h0, mul_zero] at h
  obtain ⟨x, hx⟩ :=
    ((lintegral_eq_zero_iff ((gap_Kt hS 1).measurable_coe hU.measurableSet)).1 h).exists
  exact (hS.irred 1 one_pos x U hU hn).ne' hx

private theorem gap_supp1 (hS : SG P) (x : S) : (P 1 x).IsOpenPosMeasure :=
  ⟨fun U hU hn => (hS.irred 1 one_pos x U hU hn).ne'⟩

variable [BorelSpace S]

private theorem gap_lt (hS : SG P) (hP : Perron P r φ μ) {g : S →ᵇ ℂ} (h0 : g ≠ 0)
    (hg : ∫ y, g y ∂μ = 0) {κ : ℂ} (hκ : ∀ x, ∫ y, g y ∂P 1 x = κ * g x) : ‖κ‖ < r := by
  by_contra! h
  have := hP.prob
  have := gap_supp hS hP
  have hm : StronglyMeasurable fun y => ‖g y‖ := g.continuous.norm.stronglyMeasurable
  have hb (y : S) : ‖‖g y‖‖ ≤ ‖g‖ := by simpa using g.norm_coe_le_norm y
  have hi (ν : Measure S) [IsFiniteMeasure ν] : Integrable (fun y => ‖g y‖) ν :=
    .of_bound hm.aestronglyMeasurable _ (ae_of_all _ hb)
  have hle (x : S) : r * ‖g x‖ ≤ ∫ y, ‖g y‖ ∂P 1 x := by
    grw [h, ← norm_mul, ← hκ x]
    exact norm_integral_le_integral_norm _
  have hK := gap_Kt_fin hS 1
  have hm' : StronglyMeasurable fun x => ∫ y, ‖g y‖ ∂P 1 x :=
    StronglyMeasurable.integral_kernel (κ := gap_Kt hS 1) hm
  have hi' : Integrable (fun x => ∫ y, ‖g y‖ ∂P 1 x) μ := by
    refine .of_bound hm'.aestronglyMeasurable ‖g‖ (ae_of_all _ fun x => ?_)
    exact gap_bd hS 1 x hb
  have hz : ∫ x, ((∫ y, ‖g y‖ ∂P 1 x) - r * ‖g x‖) ∂μ = 0 := by
    rw [integral_sub hi' ((hi μ).const_mul r), gap_mu hS hP zero_le_one hm hb,
      integral_const_mul]
    simp
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.2 (hle x))
    (hi'.sub ((hi μ).const_mul r))).1 hz
  obtain ⟨x, hx, hx'⟩ : ∃ x, g x ≠ 0 ∧ ∫ y, ‖g y‖ ∂P 1 x = r * ‖g x‖ := by
    by_contra! H
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 h0
    refine (g.continuous.isOpen_preimage _ isOpen_compl_singleton).measure_ne_zero μ ⟨x, hx⟩
      (measure_mono_null (fun y hy => ?_) hae)
    exact fun h' => H y hy (sub_eq_zero.1 h')
  have := gap_fin hS 1 x
  have := gap_supp1 hS x
  set a := ∫ y, g y ∂P 1 x with ha
  have ha' : r * ‖g x‖ ≤ ‖a‖ := by grw [h, ha, hκ x, norm_mul]
  have ha0 : 0 < ‖a‖ := (mul_pos hP.r_pos (norm_pos_iff.2 hx)).trans_le ha'
  have hn (y : S) : 0 ≤ ‖a‖ * ‖g y‖ - (conj a * g y).re := by
    rw [sub_nonneg, ← Complex.norm_conj a, ← norm_mul]
    exact Complex.re_le_norm _
  have hci (ν : Measure S) [IsFiniteMeasure ν] : Integrable (fun y => conj a * g y) ν :=
    (g.integrable ν).const_mul _
  have hI (ν : Measure S) [IsFiniteMeasure ν] :
      ∫ y, (‖a‖ * ‖g y‖ - (conj a * g y).re) ∂ν =
        ‖a‖ * ∫ y, ‖g y‖ ∂ν - (conj a * ∫ y, g y ∂ν).re := by
    rw [← integral_const_mul (conj a)]
    refine (integral_sub ((hi ν).const_mul _) (hci ν).re).trans ?_
    rw [integral_const_mul]
    exact congrArg _ (integral_re (hci ν))
  have h1 : ∫ y, (‖a‖ * ‖g y‖ - (conj a * g y).re) ∂P 1 x = 0 := by
    refine le_antisymm ?_ (integral_nonneg hn)
    rw [hI, ← ha, hx', Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    nlinarith
  have hc : Continuous fun y => ‖a‖ * ‖g y‖ - (conj a * g y).re := by fun_prop
  have h2 := (hc.ae_eq_iff_eq (P 1 x) continuous_const).1
    ((integral_eq_zero_iff_of_nonneg hn (((hi _).const_mul _).sub (hci _).re)).1 h1)
  have h3 : ∫ y, (‖a‖ * ‖g y‖ - (conj a * g y).re) ∂μ = 0 :=
    integral_eq_zero_of_ae (ae_of_all _ (congrFun h2))
  rw [hI, hg, mul_zero, Complex.zero_re, sub_zero] at h3
  have h4 := (mul_eq_zero.1 h3).resolve_left ha0.ne'
  have h5 := (g.continuous.norm.ae_eq_iff_eq μ continuous_const).1
    ((integral_eq_zero_iff_of_nonneg (fun y => norm_nonneg _) (hi μ)).1 h4)
  exact hx (norm_eq_zero.1 (congrFun h5 x))

variable [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]

/-- The gap, with the size of an eigenvalue at time one as its rate. -/
private theorem gap_dec (hS : SG P) (hP : Perron P r φ μ) {v : S →ᵇ ℂ} (hv : v ≠ 0)
    (hvm : ∫ y, v y ∂μ = 0) {κ : ℂ} (hκ : κ ≠ 0) (hvκ : ∀ x, ∫ y, v y ∂P 1 x = κ * v x) :
    ∃ (z : ℂ) (g : S →ᵇ ℂ), z ≠ 0 ∧ Gap P r φ μ ‖z‖ ∧ g ≠ 0 ∧ ∫ y, g y ∂μ = 0 ∧
      ∀ x, ∫ y, g y ∂P 1 x = z * g x := by
  have := hP.prob
  have := gap_supp hS hP
  have := nontrivial_of_ne v 0 hv
  obtain ⟨A, hA, hn⟩ := gap_A hS
  set m := ∫ y, φ y ∂μ with hm
  have hm0 : (m : ℂ) ≠ 0 := by
    obtain ⟨x, -⟩ := DFunLike.ne_iff.1 hv
    exact_mod_cast (integral_pos_of_integrable_nonneg_ne_zero φ.continuous (φ.integrable μ)
      (fun y => (hP.φ_pos y).le) (hP.φ_pos x).ne').ne'
  let Φ : S →ᵇ ℂ := .ofNormedAddCommGroup (fun x => (φ x : ℂ)) (by fun_prop) ‖φ‖
    fun x => by simpa using φ.norm_coe_le_norm x
  let ℓ : (S →ᵇ ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun f => (∫ y, f y ∂μ) / m
      map_add' := fun f f' => by
        simp [integral_add (f.integrable μ) (f'.integrable μ), add_div]
      map_smul' := fun c f => by simp [integral_const_mul, mul_div_assoc] } ‖(m : ℂ)‖⁻¹
    fun f => by
      have := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ f.norm_coe_le_norm)
      rw [probReal_univ, mul_one] at this
      simpa [div_eq_inv_mul] using! mul_le_mul_of_nonneg_left this (by positivity)
  have hℓ (f : S →ᵇ ℂ) : ℓ f = (∫ y, f y ∂μ) / m := rfl
  have hℓA (t : ℝ) (ht : 0 ≤ t) (f : S →ᵇ ℂ) : ℓ (A t f) = (r ^ t : ℝ) * ℓ f := by
    rw [hℓ, integral_congr_ae (ae_of_all _ (hA t ht f)),
      gap_mu hS hP ht f.continuous.stronglyMeasurable f.norm_coe_le_norm, hℓ,
      Complex.real_smul, mul_div_assoc]
  have hΦ (t : ℝ) (ht : 0 ≤ t) (x : S) : A t Φ x = (r ^ t * φ x : ℝ) := by
    rw [hA t ht, ← hP.right t ht x]
    exact integral_ofReal
  have hℓΦ : ℓ Φ = 1 := by
    rw [hℓ, div_eq_one_iff_eq hm0]
    exact integral_ofReal
  let Q : (S →ᵇ ℂ) →L[ℂ] (S →ᵇ ℂ) := 1 - ℓ.smulRight Φ
  have hQ (f : S →ᵇ ℂ) : Q f = f - ℓ f • Φ := rfl
  have hℓQ (f : S →ᵇ ℂ) : ℓ (Q f) = 0 := by simp [hQ, hℓΦ]
  set B := (A 1).comp Q with hB
  have hBc : IsCompactOperator B := (gap_cpt hS (hA 1 zero_le_one)).comp_clm Q
  have hB0 (f : S →ᵇ ℂ) (hf : ℓ f = 0) : B f = A 1 f := by simp [hB, hQ, hf]
  have hBn (n : ℕ) : ∀ f, ℓ f = 0 → (B ^ n) f = A n f := by
    induction n with
    | zero => exact fun f _ => by ext x; simp [hA, hS.zero]
    | succ n ih =>
      intro f hf
      have h1 : ℓ (A 1 f) = 0 := by rw [hℓA 1 zero_le_one, hf, mul_zero]
      rw [pow_succ, mul_apply_eq_comp, hB0 f hf, ih _ h1]
      ext x
      rw [hA _ n.cast_nonneg, hA _ (Nat.cast_nonneg _), Nat.cast_succ,
        gap_comp hS n.cast_nonneg zero_le_one x f.continuous.stronglyMeasurable
          f.norm_coe_le_norm]
      exact integral_congr_ae (ae_of_all _ (hA 1 zero_le_one f))
  obtain ⟨z, hz, hzs⟩ := spectrum.exists_nnNorm_eq_spectralRadius B
  have hκz : ‖κ‖ ≤ ‖z‖ := by
    have h1 : B v = κ • v := by
      rw [hB0 v (by rw [hℓ, hvm, zero_div])]
      ext x
      exact (hA 1 zero_le_one v x).trans (hvκ x)
    have h2 := (hBc.hasEigenvalue_iff_mem_spectrum hκ).1
      (Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 h1, hv⟩))
    have h3 : (‖κ‖₊ : ℝ≥0∞) ≤ ‖z‖₊ := by
      rw [hzs, spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun k _ => (‖k‖₊ : ℝ≥0∞)) κ h2
    exact_mod_cast h3
  have hz0 : z ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 hκ).trans_le hκz)
  obtain ⟨g, hg⟩ := ((hBc.hasEigenvalue_iff_mem_spectrum hz0).2 hz).exists_hasEigenvector
  have hgB : B g = z • g := hg.apply_eq_smul
  have hℓg : ℓ g = 0 := by
    have : ℓ (B g) = 0 := by
      rw [hB, ContinuousLinearMap.comp_apply, hℓA 1 zero_le_one, hℓQ, mul_zero]
    simpa [hgB, hz0] using this
  have hgm : ∫ y, g y ∂μ = 0 := by simpa [hℓ, hm0] using hℓg
  have hgz (x : S) : ∫ y, g y ∂P 1 x = z * g x := by
    rw [← hA 1 zero_le_one, ← hB0 g hℓg, hgB]
    rfl
  refine ⟨z, g, hz0, ⟨norm_nonneg _, gap_lt hS hP hg.2 hgm hgz, fun ρ' hρ' => ?_⟩, hg.2,
    hgm, hgz⟩
  have hr : gelfandRadius B < ρ' := by
    rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.coe_nnreal_eq, coe_nnNorm] at hzs
    rwa [← (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (gelfandRadius_nonneg _)).1 hzs]
  obtain ⟨C, hC, hCn⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt B hr
  have hρ : 0 < ρ' := (norm_nonneg z).trans_lt hρ'
  refine ⟨C * (1 + ρ'⁻¹) * ‖Q‖, fun t ht f x => ?_⟩
  set n := ⌊t⌋₊
  have hs : 0 ≤ t - n := sub_nonneg.2 (Nat.floor_le ht)
  have hs1 : t - n ≤ 1 := by linarith [Nat.lt_floor_add_one t]
  have e1 : A t (Q f) = A (t - n) ((B ^ n) (Q f)) := by
    rw [hBn n _ (hℓQ f)]
    ext y
    have := gap_comp hS hs n.cast_nonneg y (Q f).continuous.stronglyMeasurable
      (Q f).norm_coe_le_norm
    rw [sub_add_cancel] at this
    rw [hA t ht, this, hA _ hs]
    exact integral_congr_ae (ae_of_all _ fun y => (hA n n.cast_nonneg (Q f) y).symm)
  have e2 : (∫ y, f y ∂P t x) - ((r ^ t * φ x / m : ℝ) : ℂ) * ∫ y, f y ∂μ = A t (Q f) x := by
    rw [hQ, map_sub, map_smul, sub_apply, hA t ht f,
      smul_apply, hΦ t ht, hℓ]
    push_cast
    rw [smul_eq_mul]
    ring
  have e3 : ρ' ^ n ≤ (1 + ρ'⁻¹) * ρ' ^ t := by
    have h1 : ρ' ^ n = ρ'⁻¹ ^ (t - n) * ρ' ^ t := by
      rw [Real.inv_rpow hρ.le, ← Real.rpow_neg hρ.le, ← Real.rpow_add hρ, ← Real.rpow_natCast]
      ring_nf
    have h2 : ρ'⁻¹ ^ (t - n) ≤ 1 + ρ'⁻¹ := by
      rcases le_total ρ'⁻¹ 1 with h | h
      · linarith [Real.rpow_le_one (inv_pos.2 hρ).le h hs, inv_pos.2 hρ]
      · linarith [Real.rpow_le_self_of_one_le h hs1]
    grw [h1, h2]
  rw [e2]
  calc ‖A t (Q f) x‖ ≤ ‖A t (Q f)‖ := BoundedContinuousFunction.norm_coe_le_norm _ _
    _ ≤ ‖B ^ n‖ * (‖Q‖ * ‖f‖) := by
      grw [e1, hn _ hs, ContinuousLinearMap.le_opNorm, ContinuousLinearMap.le_opNorm Q]
    _ ≤ C * ((1 + ρ'⁻¹) * ρ' ^ t) * (‖Q‖ * ‖f‖) := by grw [hCn n, e3]
    _ = _ := by ring

end GapAux

end

section

/-! Spectral gap, part 3: a common eigenfunction for all times, by Fourier averages. -/

variable {d : ℕ}

section GapAux

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {P : ℝ → S → Measure S}

/-- The orbit of `g`. -/
private def gap_u (P : ℝ → S → Measure S) (g : S →ᵇ ℂ) (t : ℝ) (x : S) : ℂ := ∫ y, g y ∂P t x

/-- Averages of the orbit of `g` over a unit of time, twisted by an exponential. -/
private def gap_J (P : ℝ → S → Measure S) (g : S →ᵇ ℂ) (z : ℂ) (x : S) : ℂ :=
  ∫ t in (0 : ℝ)..1, Complex.exp (-z * t) * gap_u P g t x

private theorem gap_u_bd (hS : SG P) (g : S →ᵇ ℂ) (t : ℝ) (x : S) : ‖gap_u P g t x‖ ≤ ‖g‖ :=
  gap_bd hS t x g.norm_coe_le_norm

private theorem gap_k_bd (hS : SG P) (g : S →ᵇ ℂ) (z : ℂ) (x : S) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ‖Complex.exp (-z * t) * gap_u P g t x‖ ≤ Real.exp ‖z‖ * ‖g‖ := by
  grw [norm_mul, Complex.norm_exp_le_exp_norm, gap_u_bd hS, norm_mul, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg ht.1.le, ht.2, mul_one]

private theorem gap_J_bd (hS : SG P) (g : S →ᵇ ℂ) (z : ℂ) (x : S) :
    ‖gap_J P g z x‖ ≤ Real.exp ‖z‖ * ‖g‖ := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp ‖z‖ * ‖g‖)
    fun t ht => ?_).trans (by simp)
  exact gap_k_bd hS g z x (by rwa [uIoc_of_le zero_le_one] at ht)

variable [BorelSpace S]

private theorem gap_u_meas (hS : SG P) (g : S →ᵇ ℂ) :
    StronglyMeasurable fun z : ℝ × S => gap_u P g z.1 z.2 :=
  have := gap_K_fin hS
  StronglyMeasurable.integral_kernel (κ := gap_K hS) g.continuous.stronglyMeasurable

private theorem gap_u_int (hS : SG P) (g : S →ᵇ ℂ) (z : ℂ) (x : S) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => Complex.exp (-z * t) * gap_u P g t x) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ (by fun_prop)
  exact (intervalIntegrable_const (c := ‖g‖)).mono_fun
    ((gap_u_meas hS g).comp_measurable measurable_prodMk_right).aestronglyMeasurable
    (ae_of_all _ fun t => by simpa using gap_u_bd hS g t x)

private theorem gap_J_meas (hS : SG P) (g : S →ᵇ ℂ) (z : ℂ) : StronglyMeasurable (gap_J P g z) := by
  unfold gap_J
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  refine StronglyMeasurable.integral_prod_left' (f := fun w : ℝ × S =>
    Complex.exp (-z * w.1) * gap_u P g w.1 w.2) ?_
  exact (by fun_prop : Measurable fun w : ℝ × S => Complex.exp (-z * w.1)).stronglyMeasurable.mul
    (gap_u_meas hS g)

private theorem gap_J_eig (hS : SG P) {g : S →ᵇ ℂ} {κ z : ℂ} (hz : Complex.exp z = κ)
    (hg : ∀ x, ∫ y, g y ∂P 1 x = κ * g x) {s : ℝ} (hs : 0 ≤ s) (x : S) :
    ∫ y, gap_J P g z y ∂P s x = Complex.exp (z * s) * gap_J P g z x := by
  have := gap_fin hS s x
  set k := fun t : ℝ => Complex.exp (-z * t) * gap_u P g t x with hk
  have hki (a b : ℝ) : IntervalIntegrable k volume a b := gap_u_int hS g z x a b
  have hc {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (y : S) :
      gap_u P g (a + b) y = ∫ w, gap_u P g b w ∂P a y :=
    gap_comp hS ha hb y g.continuous.stronglyMeasurable g.norm_coe_le_norm
  have hper (t : ℝ) (ht : 0 ≤ t) : k (t + 1) = k t := by
    simp only [hk]
    have h : gap_u P g (t + 1) x = Complex.exp z * gap_u P g t x := by
      rw [hc ht zero_le_one, hz, gap_u, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ hg)
    rw [h, ← mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  have h1 : ∫ t in s..(s + 1), k t = ∫ t in (0 : ℝ)..1, k t := by
    have h2 : ∫ t in (1 : ℝ)..(s + 1), k t = ∫ t in (0 : ℝ)..s, k t := by
      have h := intervalIntegral.integral_comp_add_right (a := 0) (b := s) k 1
      rw [zero_add] at h
      rw [← h]
      exact intervalIntegral.integral_congr fun t ht => hper t (uIcc_of_le hs ▸ ht).1
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hki 0 s) (hki s (s + 1))
    rw [← intervalIntegral.integral_add_adjacent_intervals (hki 0 1) (hki 1 (s + 1)), h2,
      add_comm] at h3
    exact add_right_cancel h3
  have h4 : ∫ y, gap_J P g z y ∂P s x =
      ∫ t in (0 : ℝ)..1, Complex.exp (-z * t) * gap_u P g (s + t) x := by
    unfold gap_J
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    rw [integral_integral_swap]
    · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [integral_const_mul, hc hs ht.1.le]
    · refine Integrable.mul_bdd (c := ‖g‖) ?_ ?_ (ae_of_all _ fun w => gap_u_bd hS g w.2 w.1)
      · refine Integrable.comp_snd (f := fun t : ℝ => Complex.exp (-z * t)) ?_ _
        exact (by fun_prop : Continuous fun t : ℝ => Complex.exp (-z * t)).integrableOn_Ioc
      · exact ((gap_u_meas hS g).comp_measurable measurable_swap).aestronglyMeasurable
  rw [h4, gap_J, ← h1, ← intervalIntegral.integral_const_mul]
  have h5 := intervalIntegral.integral_comp_add_left (a := 0) (b := 1)
    (fun t => Complex.exp (z * s) * k t) s
  rw [add_zero] at h5
  rw [← h5]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [hk]
  rw [← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

private theorem gap_u_cont (hS : SG P) (g : S →ᵇ ℂ) (x : S) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s => gap_u P g s x) t := by
  have h (h : S → ℝ) (hm : Continuous h) (hb : ∀ y, |h y| ≤ ‖g‖) :
      ContinuousAt (fun s => ∫ y, h y ∂P s x) t := by
    have hD : 0 < ‖g‖ + 1 := by positivity
    rw [Metric.continuousAt_iff']
    intro ε hε
    filter_upwards [hS.time x t ht (ε / (‖g‖ + 1) / 2) (by positivity)] with s hs
    have h1 := hs (fun y => (‖g‖ + 1)⁻¹ * h y) (hm.measurable.const_mul _) fun y => by
      rw [abs_mul, abs_of_pos (inv_pos.2 hD), inv_mul_le_iff₀ hD]
      linarith [hb y]
    rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hD),
      inv_mul_le_iff₀ hD] at h1
    rw [Real.dist_eq]
    refine h1.trans_lt ?_
    field_simp
    linarith
  have h1 := h (fun y => (g y).re) (by fun_prop)
    fun y => (Complex.abs_re_le_norm _).trans (g.norm_coe_le_norm y)
  have h2 := h (fun y => (g y).im) (by fun_prop)
    fun y => (Complex.abs_im_le_norm _).trans (g.norm_coe_le_norm y)
  have e (s : ℝ) : gap_u P g s x =
      ((∫ y, (g y).re ∂P s x : ℝ) : ℂ) + (∫ y, (g y).im ∂P s x : ℝ) * Complex.I :=
    have := gap_fin hS s x
    (integral_re_add_im (g.integrable (P s x))).symm
  simp_rw [e]
  fun_prop

private theorem gap_J_ne (hS : SG P) {g : S →ᵇ ℂ} {κ z : ℂ} (hz : Complex.exp z = κ)
    (hg : ∀ x, ∫ y, g y ∂P 1 x = κ * g x) {x : S} (hx : g x ≠ 0) :
    ∃ n : ℤ, gap_J P g (z + 2 * Real.pi * Complex.I * n) x ≠ 0 := by
  by_contra! H
  set k := fun t : ℝ => Complex.exp (-z * t) * gap_u P g t x with hk
  have hm : MemLp k 2 (volume.restrict (Ioc 0 1)) := by
    refine .of_bound (gap_u_int hS g z x 0 1).1.aestronglyMeasurable (Real.exp ‖z‖ * ‖g‖) ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t => gap_k_bd hS g z x)
  have h1 (n : ℤ) : fourierCoeffOn zero_lt_one k n = 0 := by
    rw [fourierCoeffOn_eq_integral, ← H n, gap_J]
    simp only [sub_zero, div_one, one_smul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hk]
    rw [fourier_coe_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  have h2 := hasSum_sq_fourierCoeffOn zero_lt_one hm
  simp only [h1] at h2
  have h3 : ∫ t in (0 : ℝ)..1, ‖k t‖ ^ 2 = 0 := by simpa using! h2.unique (by simp)
  rw [intervalIntegral.integral_of_le zero_le_one,
    integral_eq_zero_iff_of_nonneg (fun t => by positivity) hm.integrable_norm_pow'] at h3
  have h4 : ContinuousAt k 1 := by
    refine ContinuousAt.mul (by fun_prop) (gap_u_cont hS g x one_pos)
  have h5 : k 1 ≠ 0 := by
    simp only [hk]
    rw [gap_u, hg, ← hz]
    simp [hx, Complex.exp_ne_zero]
  obtain ⟨l, hl, hl'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    (mem_nhdsWithin_of_mem_nhds (inter_mem (h4.eventually_ne h5) (Ioi_mem_nhds one_pos)))
  have h6 : volume (Ioo l 1) = 0 :=
    measure_mono_null (fun t ht => fun h => (hl' ht).1 (by simpa using h ⟨(hl' ht).2, ht.2.le⟩))
      ((ae_restrict_iff' measurableSet_Ioc).1 h3)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at h6
  exact absurd hl (not_lt.2 h6)

end GapAux

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [T2Space S]
  [LocallyCompactSpace S] [SecondCountableTopology S] {P : ℝ → S → Measure S}

/-- Given Perron data and a nonzero mean-zero eigenpair of `P 1`, the semigroup has a spectral
gap attained by a second eigenfunction. -/
private theorem gap (hS : SG P) {r : ℝ} {φ : S →ᵇ ℝ} {μ : Measure S} (hP : Perron P r φ μ)
    (h2 : ∃ v : S →ᵇ ℂ, v ≠ 0 ∧ ∫ y, v y ∂μ = 0 ∧ ∃ κ : ℂ, κ ≠ 0 ∧
      ∀ x, ∫ y, v y ∂P 1 x = κ * v x) :
    ∃ ρ : ℝ, 0 < ρ ∧ Gap P r φ μ ρ ∧ ∃ (w : ℝ) (g : S →ᵇ ℂ), Second P μ ρ w g := by
  obtain ⟨v, hv, hvm, κ, hκ, hvκ⟩ := h2
  obtain ⟨z, g, hz, hG, hg, -, hgz⟩ := gap_dec hS hP hv hvm hκ hvκ
  have hz' := norm_pos_iff.2 hz
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hg
  obtain ⟨n, hn⟩ := gap_J_ne hS (Complex.exp_log hz) hgz hx
  set c := Complex.log z + 2 * Real.pi * Complex.I * n with hc
  have hcz : Complex.exp c = z := by
    rw [hc, mul_comm _ (n : ℂ), Complex.exp_periodic.int_mul n, Complex.exp_log hz]
  have hcr : c.re = Real.log ‖z‖ := by simp [hc, Complex.log_re]
  obtain ⟨u, hu⟩ := gap_c hS one_pos (gap_J_meas hS g c).measurable (gap_J_bd hS g c)
  have hu' (y : S) : (z⁻¹ • u) y = gap_J P g c y := by
    rw [smul_apply, hu, gap_J_eig hS hcz hgz zero_le_one, Complex.ofReal_one,
      mul_one, hcz, smul_eq_mul, inv_mul_cancel_left₀ hz]
  have he (t : ℝ) (ht : 0 ≤ t) (y : S) :
      ∫ w, (z⁻¹ • u) w ∂P t y = Complex.exp (c * t) * (z⁻¹ • u) y := by
    simp_rw [hu']
    exact gap_J_eig hS hcz hgz ht y
  refine ⟨‖z‖, hz', hG, c.im, z⁻¹ • u, fun h => hn ?_, ?_, fun t ht y => ?_⟩
  · rw [← hu', h]
    rfl
  · have h1 := gap_mu hS hP zero_le_one (z⁻¹ • u).continuous.stronglyMeasurable
      (z⁻¹ • u).norm_coe_le_norm
    rw [integral_congr_ae (ae_of_all _ (he 1 zero_le_one)), integral_const_mul,
      Complex.ofReal_one, mul_one, hcz, Real.rpow_one, Complex.real_smul, ← sub_eq_zero,
      ← sub_mul] at h1
    refine (mul_eq_zero.1 h1).resolve_left fun h => hG.2.1.ne ?_
    rw [sub_eq_zero.1 h, Complex.norm_real, Real.norm_of_nonneg hP.r_pos.le]
  · rw [he t ht, Real.rpow_def_of_pos hz', ← hcr, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    conv_lhs => rw [← Complex.re_add_im c]
    push_cast
    ring

end

section

/-- Times at which `|h|` is at least a small multiple of `|h 0|`. -/
private def absK (h : ℝ → ℝ) (ε : ℝ) : Set ℝ := {t | 0 < t ∧ ε * |h 0| ≤ |h t|}

private theorem absK_meas {h : ℝ → ℝ} (hm : Measurable h) (ε : ℝ) : MeasurableSet (absK h ε) :=
  measurableSet_Ioi.inter (measurableSet_le (f := fun _ => ε * |h 0|) measurable_const
    (g := fun t => |h t|) (by fun_prop))

private theorem abs_density {h : ℝ → ℝ} (hm : Measurable h) {p : ℝ} (hp : 0 < p)
    (hper : Function.Periodic h p) (hz : ∀ᵐ t, h t ≠ 0) :
    Tendsto (fun ε => unitIntervalDensity (absK h ε)) (𝓝[>] 0) (𝓝 1) := by
  let A : ℝ → Set ℝ := fun ε => {t | |h t| < ε * |h 0|}
  have hA : ∀ ε, MeasurableSet (A ε) := fun ε =>
    measurableSet_lt (by fun_prop) measurable_const
  let F : ℝ → ℝ → ℝ := fun ε => (A ε).indicator 1
  have hF0 : ∀ ε t, 0 ≤ F ε t := fun ε t => indicator_nonneg (fun _ _ => zero_le_one) t
  have hF1 : ∀ ε t, ‖F ε t‖ ≤ 1 := fun ε t => by
    rw [Real.norm_of_nonneg (hF0 ε t)]
    exact indicator_le_self' (fun _ _ => zero_le_one) t
  have hFm : ∀ ε, Measurable (F ε) := fun ε => measurable_one.indicator (hA ε)
  have hFi : ∀ ε a b, IntervalIntegrable (F ε) volume a b := fun ε a b =>
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun (hFm ε).aestronglyMeasurable
      (ae_of_all _ fun t => by simpa using hF1 ε t)
  have hFp : ∀ ε, Function.Periodic (F ε) p := fun ε t => by
    simp only [F, A, indicator, mem_ofPred_eq, hper t, Pi.one_apply]
  have hlim : Tendsto (fun ε => ∫ t in (0 : ℝ)..0 + p, F ε t) (𝓝[>] 0) (𝓝 0) := by
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (a := 0) (b := 0 + p) (F := F) (f := fun _ => (0 : ℝ)) (l := 𝓝[>] 0) (fun _ => 1)
      (.of_forall fun ε => (hFm ε).aestronglyMeasurable)
      (.of_forall fun ε => .of_forall fun t _ => hF1 ε t) intervalIntegrable_const ?_
    · simpa using this
    · filter_upwards [hz] with t ht _
      have h1 : Tendsto (fun ε : ℝ => ε * |h 0|) (𝓝[>] 0) (𝓝 0) :=
        ((continuous_id.mul_const _).tendsto' _ _ (by simp)).mono_left nhdsWithin_le_nhds
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1.eventually_lt_const (abs_pos.2 ht)] with ε hε
      exact (indicator_of_notMem (by simpa [A] using hε.le) _).symm
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / p)
  rw [div_le_iff₀ hp] at hN
  have hlow : ∀ ε, 1 - N * (∫ t in (0 : ℝ)..0 + p, F ε t) ≤ unitIntervalDensity (absK h ε) := by
    intro ε
    have : Nonempty {T : ℝ // 0 < T} := ⟨⟨1, one_pos⟩⟩
    refine le_ciInf fun ⟨T, hT⟩ => ?_
    have h1 : ∫ t in T..T + 1, F ε t ≤ N * ∫ t in (0 : ℝ)..0 + p, F ε t := by
      have h2 := (hFp ε).intervalIntegral_add_zsmul_eq N T (hFi ε)
      rw [(hFp ε).intervalIntegral_add_eq T 0] at h2
      simp only [zsmul_eq_mul, Int.cast_natCast] at h2
      rw [← h2]
      exact intervalIntegral.integral_mono_interval le_rfl (by simp) (by linarith)
        (.of_forall (hF0 ε)) (hFi ε _ _)
    have h3 : ∫ t in T..T + 1, F ε t = volume.real (A ε ∩ Ioo T (T + 1)) := by
      rw [intervalIntegral.integral_of_le (by simp), integral_Ioc_eq_integral_Ioo,
        integral_indicator_one (hA ε), measureReal_restrict_apply (hA ε)]
    have h4 : (1 : ℝ) = volume.real (Ioo T (T + 1)) := by simp
    have h5 : Ioo T (T + 1) ⊆ (absK h ε ∩ Ioo T (T + 1)) ∪ (A ε ∩ Ioo T (T + 1)) := by
      intro t ht
      rcases le_or_gt (ε * |h 0|) |h t| with h' | h'
      · exact .inl ⟨⟨hT.trans ht.1, h'⟩, ht⟩
      · exact .inr ⟨h', ht⟩
    have h6 := (measureReal_mono h5 (measure_union_lt_top
      ((measure_mono inter_subset_right).trans_lt measure_Ioo_lt_top)
      ((measure_mono inter_subset_right).trans_lt measure_Ioo_lt_top)).ne).trans
        (measureReal_union_le (μ := volume) _ _)
    change _ ≤ volume.real (absK h ε ∩ Ioo T (T + 1))
    linarith
  have hup : ∀ ε, unitIntervalDensity (absK h ε) ≤ 1 := fun ε => by
    refine (ciInf_le ⟨0, by rintro _ ⟨T, rfl⟩; positivity⟩ ⟨1, one_pos⟩).trans ?_
    refine (measureReal_mono (μ := volume) inter_subset_right measure_Ioo_lt_top.ne).trans ?_
    simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlow hup
  simpa using (hlim.const_mul (N : ℝ)).const_sub 1

/-- The oscillating factor. -/
private def absh (w : ℝ) (z : ℂ) (t : ℝ) : ℝ := (Complex.exp (w * t * Complex.I) * z).re

private theorem absh_zero (w : ℝ) (z : ℂ) : absh w z 0 = z.re := by simp [absh]

private theorem absh_cont (w : ℝ) (z : ℂ) : Continuous (absh w z) := by
  unfold absh; fun_prop

private theorem absh_per (w : ℝ) (z : ℂ) : ∃ p, 0 < p ∧ Function.Periodic (absh w z) p := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact ⟨1, one_pos, fun t => by simp [absh]⟩
  refine ⟨|2 * Real.pi / w|, by positivity, ?_⟩
  have h : Function.Periodic (absh w z) (2 * Real.pi / w) := fun t => by
    have : (w * (t + 2 * Real.pi / w : ℝ) * Complex.I : ℂ) =
        w * t * Complex.I + 2 * Real.pi * Complex.I := by
      have : (w : ℂ) ≠ 0 := by exact_mod_cast hw
      push_cast
      field_simp
    rw [absh, this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, absh]
  rcases abs_choice (2 * Real.pi / w) with h' | h' <;> rw [h']
  exacts [h, h.neg]

private theorem absh_ae (w : ℝ) {z : ℂ} (hz : z.re ≠ 0) : ∀ᵐ t, absh w z t ≠ 0 := by
  have h : AnalyticOnNhd ℝ (absh w z) univ := fun t _ => by
    unfold absh
    have h1 : AnalyticAt ℝ (fun t : ℝ => w * t * Complex.I) t :=
      (analyticAt_const.mul (Complex.ofRealCLM.analyticAt t)).mul analyticAt_const
    exact (Complex.reCLM.analyticAt _).comp
      ((analyticAt_cexp.restrictScalars.comp h1).mul analyticAt_const)
  have h2 := h.preimage_zero_mem_codiscreteWithin (x := 0) (by rwa [absh_zero]) (mem_univ _)
    isConnected_univ
  have h3 := ae_restrict_le_codiscreteWithin (μ := volume) MeasurableSet.univ h2
  rw [Measure.restrict_univ] at h3
  filter_upwards [h3] with t ht using by simpa using ht

private theorem absK_mem (w : ℝ) (z : ℂ) {ε : ℝ} (hε : ε ≤ 1) (T : ℝ) :
    ∃ t ∈ absK (absh w z) ε, T < t := by
  obtain ⟨p, hp, hper⟩ := absh_per w z
  obtain ⟨n, hn⟩ := exists_nat_gt (max T 0 / p)
  rw [div_lt_iff₀ hp, max_lt_iff] at hn
  refine ⟨n * p, ⟨hn.2, ?_⟩, hn.1⟩
  have := hper.nat_mul n 0
  rw [zero_add] at this
  rw [this]
  exact mul_le_of_le_one_left (abs_nonneg _) hε

private theorem abs_dir {S : Type*} [MeasurableSpace S] (vol : Measure S) [SigmaFinite vol]
    {g : S → ℂ} (hg : Measurable g) (hae : ∀ᵐ x ∂vol, g x ≠ 0) :
    ∃ ζ : ℂ, ∀ᵐ x ∂vol, (ζ * g x).re ≠ 0 := by
  have hc := Measure.countable_meas_level_set_pos (μ := vol)
    (g := fun x => (g x).re / (g x).im) (by fun_prop)
  obtain ⟨s, hs⟩ := (hc.dense_compl ℝ).nonempty
  simp only [mem_compl_iff, mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hs
  refine ⟨1 + s * Complex.I, ?_⟩
  filter_upwards [hae, measure_eq_zero_iff_ae_notMem.1 hs] with x hx h1 h2
  have h3 : (g x).re = s * (g x).im := by
    simp [Complex.add_re, Complex.mul_re, add_mul] at h2
    linarith
  have h4 : (g x).im ≠ 0 := fun h0 => hx (Complex.ext (by rw [h3, h0]; simp) h0)
  exact h1 (by rw [h3, mul_div_cancel_right₀ _ h4])

end

section

section SGsec

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {P : ℝ → S → Measure S}

private theorem abs_meas (hS : SG P) (t : ℝ) : Measurable (P t) :=
  hS.meas.comp measurable_prodMk_left

private theorem abs_fin (hS : SG P) (t : ℝ) (x : S) : IsFiniteMeasure (P t x) :=
  ⟨(hS.mass t x).trans_lt ENNReal.one_lt_top⟩

private theorem abs_bind_le (hS : SG P) (t : ℝ) (ν : Measure S) [IsProbabilityMeasure ν] :
    IsFiniteMeasure (ν.bind (P t)) := by
  refine ⟨lt_of_le_of_lt ?_ ENNReal.one_lt_top⟩
  rw [Measure.bind_apply .univ (abs_meas hS t).aemeasurable]
  exact (lintegral_mono (hS.mass t)).trans (by simp)

private theorem abs_mass_pos (hS : SG P) {t : ℝ} (ht : 0 ≤ t) (ν : Measure S)
    [IsProbabilityMeasure ν] :
    0 < ν.bind (P t) univ := by
  rw [Measure.bind_apply .univ (abs_meas hS t).aemeasurable,
    lintegral_pos_iff_support (f := fun x => P t x univ)
      ((Measure.measurable_coe .univ).comp (abs_meas hS t))]
  have : (Function.support fun x => P t x univ) = univ := by
    refine eq_univ_of_forall fun x => ?_
    rcases ht.eq_or_lt with rfl | ht
    · simp [hS.zero x]
    · exact (hS.irred t ht x univ isOpen_univ ⟨x, trivial⟩).ne'
  simp [this]

private theorem abs_real {r ρ ρ' : ℝ} {φ : S →ᵇ ℝ} {μ : Measure S}
    (hG : Gap P r φ μ ρ) (h : ρ < ρ') (f : S →ᵇ ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x,
      |(∫ y, f y ∂P t x) - r ^ t * φ x / (∫ y, φ y ∂μ) * ∫ y, f y ∂μ| ≤ C * ρ' ^ t := by
  obtain ⟨C, hC⟩ := hG.2.2 ρ' h
  have h0 : 0 < ρ' := hG.1.trans_lt h
  let F : S →ᵇ ℂ := .ofNormedAddCommGroup (fun x => (f x : ℂ)) (by fun_prop) ‖f‖
    fun x => by simpa using f.norm_coe_le_norm x
  refine ⟨|C| * ‖F‖, by positivity, fun t ht x => ?_⟩
  have h1 := hC t ht F x
  simp only [F, BoundedContinuousFunction.coe_ofNormedAddCommGroup] at h1
  rw [integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.norm_real] at h1
  refine h1.trans (le_trans (le_of_eq (mul_right_comm _ _ _)) ?_)
  gcongr
  exact le_abs_self C

variable [BorelSpace S]

private theorem abs_mean_pos {φ : S →ᵇ ℝ} (h : ∀ x, 0 < φ x) (ν : Measure S)
    [IsProbabilityMeasure ν] :
    0 < ∫ x, φ x ∂ν := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (h x).le) (φ.integrable ν),
    show Function.support φ = univ from eq_univ_of_forall fun x => (h x).ne']
  simp

private theorem abs_bind (hS : SG P) (t : ℝ) (ν : Measure S) [IsProbabilityMeasure ν] (f : S →ᵇ ℝ) :
    Integrable (fun x => ∫ y, f y ∂P t x) ν ∧
      ∫ y, f y ∂ν.bind (P t) = ∫ x, ∫ y, f y ∂P t x ∂ν := by
  let κ : ProbabilityTheory.Kernel S S := ⟨P t, abs_meas hS t⟩
  have : ProbabilityTheory.IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, hS.mass t⟩
  have := abs_bind_le hS t ν
  constructor
  · refine .of_bound (C := ‖f‖) (f.continuous.stronglyMeasurable.integral_kernel
      (κ := κ)).aestronglyMeasurable (.of_forall fun x => ?_)
    have := abs_fin hS t x
    refine (norm_integral_le_of_norm_le_const (.of_forall f.norm_coe_le_norm)).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _)
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hS.mass t x))
  · have h1 := ProbabilityTheory.Kernel.integral_comp (κ := .const Unit ν) (η := κ) (a := ())
      (f := f) (by rw [ProbabilityTheory.Kernel.comp_apply]; exact f.integrable (ν.bind (P t)))
    rw [ProbabilityTheory.Kernel.comp_apply] at h1
    exact h1

private theorem abs_int (hS : SG P) {r ρ ρ' : ℝ} {φ : S →ᵇ ℝ} {μ : Measure S}
    (hG : Gap P r φ μ ρ) (h : ρ < ρ') (f : S →ᵇ ℝ) (ν : Measure S) [IsProbabilityMeasure ν] :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      |(∫ y, f y ∂ν.bind (P t)) - r ^ t * ((∫ x, φ x ∂ν) / (∫ y, φ y ∂μ)) * ∫ y, f y ∂μ| ≤
        C * ρ' ^ t := by
  obtain ⟨C, hC0, hC⟩ := abs_real hG h f
  refine ⟨C, hC0, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := abs_bind hS t ν f
  have h3 : r ^ t * ((∫ x, φ x ∂ν) / (∫ y, φ y ∂μ)) * ∫ y, f y ∂μ =
      ∫ x, r ^ t * φ x / (∫ y, φ y ∂μ) * ∫ y, f y ∂μ ∂ν := by
    rw [integral_mul_const, integral_div, integral_const_mul, mul_div_assoc]
  rw [h2, h3, ← integral_sub h1 ((((φ.integrable ν).const_mul _).div_const _).mul_const _)]
  simpa using norm_integral_le_of_norm_le_const (μ := ν)
    (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hC t ht x))

private theorem abs_mass (hS : SG P) {r ρ ρ' : ℝ} {φ : S →ᵇ ℝ} {μ : Measure S}
    [IsProbabilityMeasure μ]
    (hG : Gap P r φ μ ρ) (h : ρ < ρ') (ν : Measure S) [IsProbabilityMeasure ν] :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      |(ν.bind (P t) univ).toReal - r ^ t * ((∫ x, φ x ∂ν) / (∫ y, φ y ∂μ))| ≤ C * ρ' ^ t := by
  obtain ⟨C, hC0, hC⟩ := abs_int hS hG h (.const S 1) ν
  refine ⟨C, hC0, fun t ht => ?_⟩
  simpa [Measure.real] using hC t ht

private theorem abs_ratio (hS : SG P) {r ρ : ℝ} {φ : S →ᵇ ℝ} {μ : Measure S} (hP : Perron P r φ μ)
    (hρ : 0 < ρ) (hG : Gap P r φ μ ρ) (f : S →ᵇ ℝ) (ν : Measure S) [IsProbabilityMeasure ν]
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < Real.log (r / ρ)) :
    Tendsto (fun t : ℝ => Real.exp ((Real.log (r / ρ) - ε) * t) *
      |(∫ y, f y ∂ν.bind (P t)) / (ν.bind (P t) univ).toReal - ∫ y, f y ∂μ|) atTop (𝓝 0) := by
  have := hP.prob
  have hr := hP.r_pos
  rw [Real.log_div hr.ne' hρ.ne'] at hε' ⊢
  set l := Real.log ρ + ε / 2 with hl
  have hρ' : ρ < Real.exp l := by
    rw [← Real.log_lt_iff_lt_exp hρ]; linarith
  obtain ⟨C₁, h10, h1⟩ := abs_int hS hG hρ' f ν
  obtain ⟨C₂, h20, h2⟩ := abs_mass hS hG hρ' ν
  set a := (∫ x, φ x ∂ν) / (∫ y, φ y ∂μ)
  set I := ∫ y, f y ∂μ
  have ha : 0 < a := div_pos (abs_mean_pos hP.φ_pos ν) (abs_mean_pos hP.φ_pos μ)
  have hrt : ∀ t : ℝ, r ^ t = Real.exp (Real.log r * t) := Real.rpow_def_of_pos hr
  have hlt : ∀ t : ℝ, Real.exp l ^ t = Real.exp (l * t) := fun t => (Real.exp_mul l t).symm
  simp only [hrt, hlt] at h1 h2
  have hdec : ∀ {δ : ℝ}, 0 < δ → ∀ C : ℝ,
      Tendsto (fun t : ℝ => C * Real.exp (-δ * t)) atTop (𝓝 0) := fun hδ C => by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
  refine squeeze_zero' (.of_forall fun t => by positivity) ?_
    (hdec (half_pos hε) ((C₁ + C₂ * |I|) / (a / 2)))
  filter_upwards [eventually_ge_atTop 0, (hdec (δ := Real.log r - l) (by linarith)
    C₂).eventually_lt_const (half_pos ha)] with t ht h3
  specialize h1 t ht
  specialize h2 t ht
  set N := ∫ y, f y ∂ν.bind (P t)
  set D := (ν.bind (P t) univ).toReal
  set R := Real.exp (Real.log r * t)
  have hR : 0 < R := Real.exp_pos _
  have h4 : Real.exp (l * t) = R * Real.exp (-(Real.log r - l) * t) := by
    rw [← Real.exp_add]; ring_nf
  have h5 : R * (a / 2) ≤ D := by
    have h6 : C₂ * Real.exp (l * t) ≤ R * (a / 2) := by
      rw [h4]; nlinarith
    linarith [(abs_le.1 h2).1]
  have hD : 0 < D := lt_of_lt_of_le (by positivity) h5
  have h7 : |N - D * I| ≤ (C₁ + C₂ * |I|) * Real.exp (l * t) := by
    have h8 : N - D * I = (N - R * a * I) - (D - R * a) * I := by ring
    rw [h8]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg I)]
  have h9 : N / D - I = (N - D * I) / D := by field_simp
  rw [h9, abs_div, abs_of_pos hD]
  calc _ ≤ Real.exp ((Real.log r - Real.log ρ - ε) * t) *
        ((C₁ + C₂ * |I|) * Real.exp (l * t) / (R * (a / 2))) := by gcongr
    _ = (C₁ + C₂ * |I|) / (a / 2) *
        (Real.exp ((Real.log r - Real.log ρ - ε) * t) * Real.exp (l * t) / R) := by
      field_simp
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_sub]
      congr 2
      rw [hl]; ring

end SGsec

end

section

private theorem abs_re {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    (ν : Measure S) [IsFiniteMeasure ν] (g : S →ᵇ ℂ) (ζ : ℂ) :
    ∫ y, (ζ * g y).re ∂ν = (ζ * ∫ y, g y ∂ν).re := by
  rw [← integral_const_mul]
  exact integral_re ((g.integrable ν).const_mul ζ)

private theorem abs_sharp {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : ℝ → S → Measure S} (hS : SG P) {r ρ : ℝ} {φ : S →ᵇ ℝ} {μ : Measure S}
    (hP : Perron P r φ μ) (hρ : 0 < ρ) (hG : Gap P r φ μ ρ) {w : ℝ} {g : S →ᵇ ℂ}
    (h2 : Second P μ ρ w g) {ζ : ℂ} {x : S} (hx : (ζ * g x).re ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : ℝ => Real.exp ((Real.log (r / ρ) + ε) * t) *
      |(∫ y, (ζ * g y).re ∂P t.toNNReal x) / (P t.toNNReal x univ).toReal -
        ∫ y, (ζ * g y).re ∂μ|) (atTop ⊓ 𝓟 (absK (absh w (ζ * g x)) ε)) atTop := by
  have := hP.prob
  have hr := hP.r_pos
  obtain ⟨C, hC0, hC⟩ := abs_mass hS hG hG.2.1 (.dirac x)
  set a := (∫ x, φ x ∂.dirac x) / (∫ y, φ y ∂μ)
  have ha : 0 < a := div_pos (abs_mean_pos hP.φ_pos _) (abs_mean_pos hP.φ_pos μ)
  set c := ε * |absh w (ζ * g x) 0|
  have hc : 0 < c := mul_pos hε (abs_pos.2 (by rwa [absh_zero]))
  have hlim : Tendsto (fun t : ℝ => Real.exp (ε * t) * (c / (a + C)))
      (atTop ⊓ 𝓟 (absK (absh w (ζ * g x)) ε)) atTop :=
    ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hε)).atTop_mul_const
      (by positivity)).mono_left inf_le_left
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with t ⟨ht, hKt⟩
  have := abs_fin hS t x
  specialize hC t ht.le
  have hpos := abs_mass_pos hS ht.le (.dirac x)
  rw [Measure.dirac_bind (abs_meas hS t)] at hC hpos
  rw [Real.coe_toNNReal t ht.le, abs_re, abs_re, h2.2.1, h2.2.2 t ht.le x]
  have hD : 0 < (P t x univ).toReal := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have h3 : (ζ * ((ρ ^ t : ℝ) * Complex.exp (w * t * Complex.I) * g x)).re =
      ρ ^ t * absh w (ζ * g x) t := by
    rw [absh, ← Complex.re_ofReal_mul]; ring_nf
  rw [h3, mul_zero, Complex.zero_re, sub_zero, abs_div, abs_of_pos hD, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hρ t)]
  have h4 : (P t x univ).toReal ≤ (a + C) * r ^ t := by linarith [(abs_le.1 hC).2]
  have h5 : Real.exp (ε * t) = Real.exp ((Real.log (r / ρ) + ε) * t) * ρ ^ t / r ^ t := by
    rw [Real.rpow_def_of_pos hρ, Real.rpow_def_of_pos hr, ← Real.exp_add, ← Real.exp_sub,
      Real.log_div hr.ne' hρ.ne']
    ring_nf
  have hrt := Real.rpow_pos_of_pos hr t
  calc _ = Real.exp ((Real.log (r / ρ) + ε) * t) * (ρ ^ t * c / ((a + C) * r ^ t)) := by
        rw [h5]; field_simp
    _ ≤ _ := by gcongr

section SGsec

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [T2Space S]
  [LocallyCompactSpace S] [SecondCountableTopology S] {P : ℝ → S → Measure S}

/-- The conclusion for an abstract semigroup. -/
private theorem abstract_final (hS : SG P) {r : ℝ} {φ : S →ᵇ ℝ} {μ : Measure S}
    (hP : Perron P r φ μ) {ρ : ℝ} (hρ : 0 < ρ) (hG : Gap P r φ μ ρ) {w : ℝ} {g : S →ᵇ ℂ}
    (h2 : Second P μ ρ w g) (vol : Measure S) [SigmaFinite vol]
    (hae : ∀ᵐ x ∂vol, g x ≠ 0)
    (KL : Measure S → ℝ≥0 → Measure S) (hKL : ∀ ν t, KL ν t = ν.bind (P t)) :
    ∃ (μ₁ : Measure S) (r₁ ε₀ : ℝ),
      (IsProbabilityMeasure μ₁ ∧ ∀ t : ℝ≥0, 0 < KL μ₁ t univ ∧
        KL μ₁ t = (KL μ₁ t univ) • μ₁) ∧
      (∀ ν : Measure S, (IsProbabilityMeasure ν ∧ ∀ t : ℝ≥0, 0 < KL ν t univ ∧
        KL ν t = (KL ν t univ) • ν) → ν = μ₁) ∧
      0 < r₁ ∧ 0 < ε₀ ∧ ε₀ ≤ r₁ ∧
      (∀ ν : Measure S, IsProbabilityMeasure ν →
        (∀ t : ℝ≥0, 0 < KL ν t univ) ∧
        ∀ f : S →ᵇ ℝ, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          Tendsto (fun t : ℝ≥0 => Real.exp ((r₁ - ε) * t) *
            |(∫ y, f y ∂KL ν t) / (KL ν t univ).toReal - ∫ y, f y ∂μ₁|) atTop (𝓝 0)) ∧
      (∃ f : S →ᵇ ℝ, ∀ᵐ x ∂vol,
        ∃ K : ℝ → Set ℝ,
          (∀ ε : ℝ, 0 < ε → ε < ε₀ → MeasurableSet (K ε) ∧ K ε ⊆ Ioi 0) ∧
          (∀ ε₁ ε₂ : ℝ, 0 < ε₁ → ε₁ < ε₂ → ε₂ < ε₀ → K ε₂ ⊆ K ε₁) ∧
          Tendsto (fun ε : ℝ => unitIntervalDensity (K ε)) (𝓝[>] 0) (𝓝 1) ∧
          (∀ ε : ℝ, 0 < ε → ε < ε₀ →
            (∀ T : ℝ, ∃ t ∈ K ε, T < t) ∧
            Tendsto (fun t : ℝ => Real.exp ((r₁ + ε) * t) *
              |(∫ y, f y ∂KL (Measure.dirac x) t.toNNReal) /
                (KL (Measure.dirac x) t.toNNReal univ).toReal -
                ∫ y, f y ∂μ₁|) (atTop ⊓ Filter.principal (K ε)) atTop)) := by
  have := hP.prob
  have hr₁ : 0 < Real.log (r / ρ) := Real.log_pos ((one_lt_div hρ).2 hG.2.1)
  have hpos : ∀ ν : Measure S, IsProbabilityMeasure ν → ∀ t : ℝ≥0, 0 < KL ν t univ :=
    fun ν _ t => hKL ν t ▸ abs_mass_pos hS t.2 ν
  have hmain : ∀ ν : Measure S, IsProbabilityMeasure ν → ∀ f : S →ᵇ ℝ, ∀ ε : ℝ, 0 < ε →
      ε < Real.log (r / ρ) → Tendsto (fun t : ℝ≥0 => Real.exp ((Real.log (r / ρ) - ε) * t) *
        |(∫ y, f y ∂KL ν t) / (KL ν t univ).toReal - ∫ y, f y ∂μ|) atTop (𝓝 0) := by
    intro ν _ f ε h1 h3
    simp only [hKL]
    exact (abs_ratio hS hP hρ hG f ν h1 h3).comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  refine ⟨μ, Real.log (r / ρ), min (Real.log (r / ρ)) 1, ⟨this, fun t => ⟨hpos μ this t, ?_⟩⟩,
    fun ν ⟨hν, hq⟩ => ?_, hr₁, lt_min hr₁ one_pos, min_le_left _ _,
    fun ν hν => ⟨hpos ν hν, fun f ε h1 h3 => hmain ν hν f ε h1 (h3.trans_le (min_le_left _ _))⟩, ?_⟩
  · have h1 : ∀ A, MeasurableSet A → KL μ t A = ENNReal.ofReal (r ^ (t : ℝ)) * μ A :=
      fun A hA => by
        rw [hKL, Measure.bind_apply hA (abs_meas hS t).aemeasurable, hP.left t t.2 A hA]
    ext A hA
    rw [smul_apply, h1 A hA, h1 univ .univ, measure_univ, mul_one, smul_eq_mul]
  · have := TopologicalSpace.metrizableSpace_of_t3_secondCountable S
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    have h1 := hmain ν hν f _ (half_pos hr₁) (half_lt_self hr₁)
    have h3 : ∀ t : ℝ≥0, (∫ y, f y ∂KL ν t) / (KL ν t univ).toReal = ∫ y, f y ∂ν := fun t => by
      have := abs_bind_le hS t ν
      rw [← hKL] at this
      have h4 := ENNReal.toReal_pos (hq t).1.ne' (measure_ne_top _ _)
      rw [(hq t).2, integral_smul_measure, ← (hq t).2, smul_eq_mul, mul_div_cancel_left₀ _ h4.ne']
    simp only [h3] at h1
    by_contra hne
    have h5 : 0 < |∫ y, f y ∂ν - ∫ y, f y ∂μ| := abs_pos.2 (sub_ne_zero.2 hne)
    refine absurd (h1.eventually_lt_const h5) (not_eventually.2 (.of_forall fun t => ?_))
    exact not_lt.2 (le_mul_of_one_le_left h5.le (Real.one_le_exp (by
      have := t.2
      rw [sub_half]; positivity)))
  · obtain ⟨ζ, hζ⟩ := abs_dir vol g.continuous.measurable hae
    refine ⟨.ofNormedAddCommGroup (fun x => (ζ * g x).re) (by fun_prop) (‖ζ‖ * ‖g‖) fun x =>
      ((Complex.abs_re_le_norm _).trans_eq (norm_mul _ _)).trans (by
        gcongr; exact g.norm_coe_le_norm x), ?_⟩
    filter_upwards [hζ] with x hx
    have hc := absh_cont w (ζ * g x)
    obtain ⟨p, hp, hper⟩ := absh_per w (ζ * g x)
    refine ⟨absK (absh w (ζ * g x)), fun ε _ _ => ⟨absK_meas hc.measurable ε, fun t ht => ht.1⟩,
      fun ε₁ ε₂ _ h _ t ht => ⟨ht.1, le_trans (by gcongr) ht.2⟩,
      abs_density hc.measurable hp hper (absh_ae w hx), fun ε h1 h3 =>
      ⟨absK_mem w _ (h3.le.trans (min_le_right _ _)), ?_⟩⟩
    simp only [hKL, Measure.dirac_bind (abs_meas hS _),
      BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    exact abs_sharp hS hP hρ hG h2 hx h1

end SGsec

end

section

open scoped ENNReal NNReal BigOperators BoundedContinuousFunction ContDiff Convolution

variable {d : ℕ}

/-- Convolution of the restriction of `u` to `K` with `g`. -/
private def mol_V (K : Set (E d)) (u : E d → ℂ) (g : E d → ℝ) : E d → ℂ :=
  K.indicator u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] g

private theorem mol_V_eq {K : Set (E d)} (hK : IsCompact K) (u : E d → ℂ) (g : E d → ℝ) (y : E d) :
    mol_V K u g y = ∫ w in K, g (y - w) • u w := by
  rw [← integral_indicator hK.measurableSet, mol_V, convolution_def]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  by_cases hw : w ∈ K <;> simp [hw]

private theorem mol_isOpen : IsOpen (orthant d) := by
  simp only [orthant, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

private theorem mol_int {K : Set (E d)} (hK : IsCompact K) (hKo : K ⊆ orthant d) {u : E d → ℂ}
    (hu : ContinuousOn u (orthant d)) {F : E d → ℝ} (hF : ContinuousOn F K) :
    IntegrableOn (fun w => F w • u w) K :=
  (hF.smul (hu.mono hKo)).integrableOn_compact hK

private theorem mol_loc {K : Set (E d)} (hK : IsCompact K) (hKo : K ⊆ orthant d) {u : E d → ℂ}
    (hu : ContinuousOn u (orthant d)) : LocallyIntegrable (K.indicator u) :=
  (((hu.mono hKo).integrableOn_compact hK).integrable_indicator hK.measurableSet).locallyIntegrable

private theorem mol_pd_smooth {g : E d → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin d) : ContDiff ℝ ∞
    (pd i g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem mol_pd_supp {g : E d → ℝ} (hg : HasCompactSupport g) (i : Fin d) :
    HasCompactSupport (pd i g) := hg.fderiv_apply ℝ _

private theorem mol_pd_V {K : Set (E d)} (hK : IsCompact K) (hKo : K ⊆ orthant d) {u : E d → ℂ}
    (hu : ContinuousOn u (orthant d)) {g : E d → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (i : Fin d) :
    pd i (mol_V K u g) = mol_V K u (pd i g) := by
  ext1 y
  have h1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  rw [pd, mol_V, (hgc.hasFDerivAt_convolution_right _ (mol_loc hK hKo hu) h1 y).fderiv,
    convolution_precompR_apply _ (mol_loc hK hKo hu) (hgc.fderiv ℝ)
      (h1.continuous_fderiv one_ne_zero)]
  rfl

private theorem mol_pd_refl {g : E d → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin d) (y : E d) :
    pd i (fun w => g (y - w)) = fun w => -pd i g (y - w) := by
  ext1 w
  have h := ((hg.differentiable (by simp)) (y - w)).hasFDerivAt.comp w
    ((hasFDerivAt_id w).const_sub y)
  have h2 : HasFDerivAt (fun w => g (y - w)) _ w := h
  simp [pd, h2.fderiv]

private theorem mol_pd_c {c : E d → E d} (hc : ContDiffOn ℝ 1 c (orthant d)) (i : Fin d) :
    ContinuousOn (pd i fun z => c z i) (orthant d) :=
  ((contDiffOn_pi.1 hc i).continuousOn_fderiv_of_isOpen mol_isOpen le_rfl).clm_apply
    continuousOn_const

/-- The residual of a convolution as a commutator. -/
private theorem mol_res {c : E d → E d} (hc : ContDiffOn ℝ 1 c (orthant d)) {ν : ℂ} {u : E d → ℂ}
    (hu : ContinuousOn u (orthant d))
    (hw : ∀ ζ : E d → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ orthant d →
      ∫ x, u x * ((∑ i, (pd i (pd i ζ) x / 2 - pd i (fun y => c y i * ζ y) x) : ℝ) : ℂ) =
        ν * ∫ x, u x * (ζ x : ℂ))
    {K : Set (E d)} (hK : IsCompact K) (hKo : K ⊆ orthant d) {g : E d → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {y : E d}
    (hy : ∀ w, y - w ∈ tsupport g → w ∈ K) :
    Res c ν (mol_V K u g) y = ∫ w in K, (∑ i, ((c y i - c w i) * pd i g (y - w) +
      pd i (fun z => c z i) w * g (y - w))) • u w := by
  have hs : tsupport (fun w => g (y - w)) ⊆ K := by
    have := tsupport_comp_eq_preimage g (Homeomorph.subLeft y)
    intro w h
    exact hy w (by simpa using (this ▸ h : w ∈ Homeomorph.subLeft y ⁻¹' tsupport g))
  have hz : ∀ w ∉ K, (fun w => g (y - w)) =ᶠ[𝓝 w] 0 := fun w h =>
    notMem_tsupport_iff_eventuallyEq.1 fun h' => h (hs h')
  have hw' := hw (fun w => g (y - w)) (hg.comp (contDiff_const.sub contDiff_id))
    (hgc.comp_homeomorph (Homeomorph.subLeft y)) (hs.trans hKo)
  have e1 : ν * mol_V K u g y = ν * ∫ x, u x * (g (y - x) : ℂ) := by
    have : ∫ x in K, u x * (g (y - x) : ℂ) = ∫ x, u x * (g (y - x) : ℂ) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun w h => by simp [(hz w h).self_of_nhds]
    simp [mol_V_eq hK, ← this, mul_comm]
  have e2 : ∀ i, pd i (pd i fun w => g (y - w)) = fun w => pd i (pd i g) (y - w) := fun i => by
    have := mol_pd_refl (mol_pd_smooth hg i) i y
    rw [mol_pd_refl hg]
    ext1 w
    have h3 := congrFun this w
    simp only [pd] at h3 ⊢
    rw [fderiv_fun_neg]
    simp [h3]
  have e3 : ∀ w ∈ K, ∀ i, pd i (fun z => c z i * g (y - z)) w =
      -(c w i * pd i g (y - w)) + pd i (fun z => c z i) w * g (y - w) := fun w h i => by
    have h1 : DifferentiableAt ℝ (fun z => c z i) w :=
      ((contDiffOn_pi.1 hc i).contDiffAt (mol_isOpen.mem_nhds (hKo h))).differentiableAt
        one_ne_zero
    have h2 : DifferentiableAt ℝ (fun z => g (y - z)) w :=
      (hg.differentiable (by simp)).differentiableAt.comp w (by fun_prop)
    have h3 := congrFun (mol_pd_refl hg i y) w
    simp only [pd] at h3 ⊢
    rw [fderiv_fun_mul h1 h2]
    simp [h3]
    ring
  have e4 : ν * mol_V K u g y = ∫ w in K, (∑ i, (pd i (pd i g) (y - w) / 2 +
      c w i * pd i g (y - w) - pd i (fun z => c z i) w * g (y - w))) • u w := by
    rw [e1, ← hw', ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)]
    · refine setIntegral_congr_fun hK.measurableSet fun w h => ?_
      simp only [e2, e3 w h, Complex.real_smul, mul_comm (u w)]
      congr 3
      ext i
      ring
    · intro w h
      have h1 : ∀ i, (fun z => c z i * g (y - z)) =ᶠ[𝓝 w] 0 := fun i => by
        filter_upwards [hz w h] with z hz'
        simp only [Pi.zero_apply] at hz' ⊢
        rw [hz', mul_zero]
      have h2 : ∀ i, pd i (pd i fun w => g (y - w)) w = 0 := fun i => by
        have : pd i (fun w => g (y - w)) =ᶠ[𝓝 w] 0 := by
          filter_upwards [(hz w h).fderiv (𝕜 := ℝ)] with z hz'
          simp [pd, hz']
        rw [pd, this.fderiv_eq]
        simp
      have h3 : ∀ i, pd i (fun z => c z i * g (y - z)) w = 0 := fun i => by
        rw [pd, (h1 i).fderiv_eq]
        simp
      simp [h2, h3]
  have hcont : ∀ {f : E d → ℝ}, ContDiff ℝ ∞ f → ContinuousOn (fun w => f (y - w)) K :=
    fun hf => (hf.continuous.comp (by fun_prop)).continuousOn
  have hp := fun i => mol_pd_smooth hg i
  have hpp := fun i => mol_pd_smooth (hp i) i
  have hci : ∀ i, ContinuousOn (fun w => c w i) K := fun i =>
    ((contDiffOn_pi.1 hc i).continuousOn).mono hKo
  have hdc : ∀ i, ContinuousOn (pd i fun z => c z i) K := fun i => (mol_pd_c hc i).mono hKo
  have e5 : ∀ i, pd i (pd i (mol_V K u g)) y / 2 + (c y i : ℂ) * pd i (mol_V K u g) y =
      ∫ w in K, (pd i (pd i g) (y - w) / 2 + c y i * pd i g (y - w)) • u w := fun i => by
    rw [mol_pd_V hK hKo hu hg hgc, mol_pd_V hK hKo hu (hp i) (mol_pd_supp hgc i),
      mol_V_eq hK, mol_V_eq hK, ← integral_div, ← integral_const_mul, ← integral_add]
    · refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [Complex.real_smul]
      push_cast
      ring
    · exact (mol_int hK hKo hu (hcont (hpp i))).div_const 2
    · exact (mol_int hK hKo hu (hcont (hp i))).const_mul _
  rw [Res, e4, Finset.sum_congr rfl fun i _ => e5 i, ← integral_finsetSum, ← integral_sub]
  · refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [← Finset.sum_smul, ← sub_smul, ← Finset.sum_sub_distrib]
    congr 2
    ext i
    ring
  · exact integrable_finsetSum _ fun i _ => mol_int hK hKo hu
      (((hcont (hpp i)).div_const 2).add (continuousOn_const.mul (hcont (hp i))))
  · exact mol_int hK hKo hu (continuousOn_finsetSum _ fun i _ =>
      (((hcont (hpp i)).div_const 2).add ((hci i).mul (hcont (hp i)))).sub
        ((hdc i).mul (hcont hg)))
  · exact fun i _ => mol_int hK hKo hu
      (((hcont (hpp i)).div_const 2).add (continuousOn_const.mul (hcont (hp i))))

end

section

open MeasureTheory Filter Set Topology Metric

variable {d : ℕ}

/-- The point `y - z / (j + 1)`. -/
private def mol_s (p : ℕ × E d) (z : E d) : E d := p.2 - ((p.1 : ℝ) + 1)⁻¹ • z

private theorem mol_ev {x₀ : E d} {P : E d → Prop} (hP : ∀ᶠ w in 𝓝 x₀, P w) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 x₀, ∀ z ∈ closedBall (0 : E d) 1, P (mol_s p z) := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 hP
  have h1 : ∀ᶠ j : ℕ in atTop, ((j : ℝ) + 1)⁻¹ < ε / 2 := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simp only [one_div] at this
    exact this.eventually_lt_const (half_pos hε)
  filter_upwards [h1.prod_mk (ball_mem_nhds x₀ (half_pos hε))] with p hp z hz
  refine h _ ?_
  rw [mem_ball_iff_norm, mol_s, sub_right_comm]
  have h2 : ‖((p.1 : ℝ) + 1)⁻¹ • z‖ ≤ ((p.1 : ℝ) + 1)⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (by simpa using hz)
  have h3 : ‖p.2 - x₀‖ < ε / 2 := by simpa [dist_eq_norm] using hp.2
  linarith [norm_sub_le (p.2 - x₀) (((p.1 : ℝ) + 1)⁻¹ • z), hp.1]

private theorem mol_tend (x₀ z : E d) :
    Tendsto (fun p => mol_s p z) ((atTop : Filter ℕ) ×ˢ 𝓝 x₀) (𝓝 x₀) := by
  have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simp only [one_div] at this
  simpa [mol_s] using tendsto_snd.sub ((this.comp tendsto_fst).smul_const z)

private theorem mol_scale {K : Set (E d)} (hK : IsCompact K) (u : E d → ℂ) (B : E d → ℝ)
    (p : ℕ × E d) : ∫ w in K, (((p.1 : ℝ) + 1) ^ d * B w) • u w =
      ∫ z, B (mol_s p z) • K.indicator u (mol_s p z) := by
  have hr : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
  have h1 := Measure.integral_comp_smul (volume : Measure (E d))
    (fun z => B (p.2 - z) • K.indicator u (p.2 - z)) ((p.1 : ℝ) + 1)⁻¹
  have h2 := integral_sub_left_eq_self (μ := (volume : Measure (E d)))
    (fun z => B z • K.indicator u z) p.2
  simp only [mol_s]
  rw [h1, h2, ← integral_smul, ← integral_indicator hK.measurableSet]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  by_cases hw : w ∈ K
  · simp [hw, abs_of_pos hr, mul_assoc]
  · simp [hw]

private theorem mol_scale_int {K : Set (E d)} (hK : IsCompact K) (hKo : K ⊆ orthant d) {u : E d → ℂ}
    (hu : ContinuousOn u (orthant d)) {B : E d → ℝ} (hB : ContinuousOn B K) (p : ℕ × E d) :
    Integrable fun z => B (mol_s p z) • K.indicator u (mol_s p z) := by
  have h := ((mol_int hK hKo hu hB).integrable_indicator hK.measurableSet).comp_sub_left p.2
  have h2 := h.comp_smul (R := ((p.1 : ℝ) + 1)⁻¹) (by positivity)
  refine h2.congr (ae_of_all _ fun z => ?_)
  by_cases hw : p.2 - ((p.1 : ℝ) + 1)⁻¹ • z ∈ K <;> simp [mol_s, hw]

/-- Dominated convergence for the rescaled integrals. -/
private theorem mol_dct {K : Set (E d)} (hKo : K ⊆ orthant d) {u : E d → ℂ}
    (hu : ContinuousOn u (orthant d)) {x₀ : E d} (hx : K ∈ 𝓝 x₀) {A : ℕ × E d → E d → ℝ}
    {A₀ : E d → ℝ} {C : ℝ} (h0 : ∀ p, ∀ z ∉ closedBall (0 : E d) 1, A p z = 0)
    (hb : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 x₀, ∀ z ∈ closedBall (0 : E d) 1, |A p z| ≤ C)
    (hl : ∀ z, Tendsto (fun p => A p z) ((atTop : Filter ℕ) ×ˢ 𝓝 x₀) (𝓝 (A₀ z)))
    (hm : ∀ p, Integrable fun z => A p z • K.indicator u (mol_s p z)) :
    Tendsto (fun p => ∫ z, A p z • K.indicator u (mol_s p z)) ((atTop : Filter ℕ) ×ˢ 𝓝 x₀)
      (𝓝 ((∫ z, A₀ z) • u x₀)) := by
  have hc : ContinuousAt (K.indicator u) x₀ :=
    (hu.continuousAt (mem_of_superset hx hKo)).congr
      (by filter_upwards [hx] with w hw using (indicator_of_mem hw u).symm)
  have hu0 : K.indicator u x₀ = u x₀ := indicator_of_mem (mem_of_mem_nhds hx) u
  rw [← integral_smul_const]
  refine tendsto_integral_filter_of_dominated_convergence
    ((closedBall (0 : E d) 1).indicator fun _ => C * (‖u x₀‖ + 1))
    (Eventually.of_forall fun p => (hm p).aestronglyMeasurable) ?_
    ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne))
    (ae_of_all _ fun z => (hl z).smul (hu0 ▸ hc.tendsto.comp (mol_tend x₀ z)))
  have h1 : ∀ᶠ w in 𝓝 x₀, ‖K.indicator u w‖ ≤ ‖u x₀‖ + 1 :=
    (hu0 ▸ hc.norm.tendsto).eventually_le_const (lt_add_one _)
  filter_upwards [hb, mol_ev h1] with p h2 h3
  refine ae_of_all _ fun z => ?_
  by_cases hz : z ∈ closedBall (0 : E d) 1
  · rw [indicator_of_mem hz, norm_smul]
    exact mul_le_mul (h2 z hz) (h3 z hz) (norm_nonneg _) ((abs_nonneg _).trans (h2 z hz))
  · simp [h0 p z hz, indicator_of_notMem hz]

private theorem mol_lim {f : E d → ℝ} {x₀ : E d} (hf : ContDiffAt ℝ 1 f x₀) (z : E d) :
    Tendsto (fun p => ((p.1 : ℝ) + 1) * (f p.2 - f (mol_s p z))) ((atTop : Filter ℕ) ×ˢ 𝓝 x₀)
      (𝓝 (fderiv ℝ f x₀ z)) := by
  have h := (hf.hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.comp_tendsto
    ((tendsto_snd (f := (atTop : Filter ℕ))).prodMk_nhds (mol_tend x₀ z))
  have h2 := ((Asymptotics.isBigO_refl (fun p : ℕ × E d => (p.1 : ℝ) + 1) _).smul_isLittleO
    h).trans_isBigO (k := fun _ => (1 : ℝ)) (Asymptotics.IsBigO.of_bound ‖z‖
      (Eventually.of_forall fun p => ?_))
  · rw [Asymptotics.isLittleO_one_iff] at h2
    have h3 := h2.add_const (fderiv ℝ f x₀ z)
    rw [zero_add] at h3
    refine h3.congr fun p => ?_
    have hr : (p.1 : ℝ) + 1 ≠ 0 := by positivity
    simp [mol_s, mul_sub, hr]
  · have hr : (p.1 : ℝ) + 1 ≠ 0 := by positivity
    simp [mol_s, smul_smul, hr]

private theorem mol_bd {f : E d → ℝ} {x₀ : E d} (hf : ContDiffAt ℝ 1 f x₀) :
    ∃ C, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 x₀, ∀ z ∈ closedBall (0 : E d) 1,
      |((p.1 : ℝ) + 1) * (f p.2 - f (mol_s p z))| ≤ C := by
  obtain ⟨L, s, hs, hL⟩ := (hf.hasStrictFDerivAt_fderiv one_ne_zero).exists_lipschitzOnWith
  refine ⟨L, ?_⟩
  filter_upwards [mol_ev hs, tendsto_snd.eventually hs] with p h1 h2 z hz
  have hr : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
  have h3 := hL.norm_sub_le h2 (h1 z hz)
  have h4 : ‖p.2 - mol_s p z‖ ≤ ((p.1 : ℝ) + 1)⁻¹ := by
    rw [mol_s, sub_sub_cancel, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (by simpa using hz)
  rw [abs_mul, abs_of_pos hr, ← Real.norm_eq_abs]
  calc _ ≤ ((p.1 : ℝ) + 1) * (L * ((p.1 : ℝ) + 1)⁻¹) := by gcongr; exact h3.trans (by gcongr)
    _ = L := by field_simp

private theorem mol_ibp {ρ : E d → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (i : Fin d)
    (L : E d →L[ℝ] ℝ) : ∫ z, (L z * pd i ρ z + L (Pi.single i 1) * ρ z) = 0 := by
  have h1 : Integrable fun z => L z * pd i ρ z :=
    (L.continuous.mul (mol_pd_smooth hρ i).continuous).integrable_of_hasCompactSupport
      (mol_pd_supp hρc i).mul_left
  have h2 : Integrable fun z => L (Pi.single i 1) * ρ z :=
    (hρ.continuous.integrable_of_hasCompactSupport hρc).const_mul _
  have h3 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (E d)))
    (f := L) (g := ρ) (v := Pi.single i 1) (by simpa using h2) h1
    ((L.continuous.mul hρ.continuous).integrable_of_hasCompactSupport hρc.mul_left)
    (fun _ _ => L.differentiableAt) (fun _ _ => hρ.differentiable (by simp) _)
  rw [integral_add h1 h2]
  simp only [pd, ContinuousLinearMap.fderiv] at h3 ⊢
  rw [h3, neg_add_cancel]

end

section

open MeasureTheory Filter Set Topology Metric

variable {d : ℕ}

/-- The rescaled mollifier. -/
private def mol_g (ρ : E d → ℝ) (j : ℕ) (x : E d) : ℝ := ((j : ℝ) + 1) ^ d * ρ (((j : ℝ) + 1) • x)

private theorem mol_g_smooth {ρ : E d → ℝ} (hρ : ContDiff ℝ ∞ ρ) (j : ℕ) : ContDiff ℝ ∞
    (mol_g ρ j) :=
  contDiff_const.mul (hρ.comp (contDiff_const_smul _))

private theorem mol_g_supp {ρ : E d → ℝ} (hρ : HasCompactSupport ρ) (j : ℕ) :
    HasCompactSupport (mol_g ρ j) :=
  (hρ.comp_smul (by positivity : (j : ℝ) + 1 ≠ 0)).mul_left

private theorem mol_g_pd {ρ : E d → ℝ} (hρ : ContDiff ℝ ∞ ρ) (j : ℕ) (i : Fin d) (x : E d) :
    pd i (mol_g ρ j) x =
      ((j : ℝ) + 1) ^ d * (((j : ℝ) + 1) * pd i ρ (((j : ℝ) + 1) • x)) := by
  have h := (((hρ.differentiable (by simp)) (((j : ℝ) + 1) • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul ((j : ℝ) + 1))).const_mul (((j : ℝ) + 1) ^ d)
  have h2 : HasFDerivAt (mol_g ρ j) _ x := h
  simp [pd, h2.fderiv]

private theorem mol_s_inv (p : ℕ × E d) (z : E d) : ((p.1 : ℝ) + 1) • (p.2 - mol_s p z) = z := by
  have hr : (p.1 : ℝ) + 1 ≠ 0 := by positivity
  simp [mol_s, smul_smul, hr]

/-- The mollified functions converge locally uniformly. -/
private theorem mol_conv {K : Set (E d)} (hK : IsCompact K) (hKo : K ⊆ orthant d) {u : E d → ℂ}
    (hu : ContinuousOn u (orthant d)) {ρ : E d → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ closedBall 0 1) (hρ1 : ∫ z, ρ z = 1) {x₀ : E d} (hx : K ∈ 𝓝 x₀) :
    Tendsto (fun p : ℕ × E d => mol_V K u (mol_g ρ p.1) p.2) (atTop ×ˢ 𝓝 x₀) (𝓝 (u x₀)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E d) 1).exists_bound_of_continuousOn
    hρ.continuous.continuousOn
  have key : ∀ p : ℕ × E d, mol_V K u (mol_g ρ p.1) p.2 =
      ∫ z, ρ z • K.indicator u (mol_s p z) := fun p => by
    have h := mol_scale hK u (fun w => ρ (((p.1 : ℝ) + 1) • (p.2 - w))) p
    simp only [mol_s_inv] at h
    rw [mol_V_eq hK, ← h]
    rfl
  simp only [key]
  have h := mol_dct (A := fun _ => ρ) hKo hu hx
    (fun p z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hρs h))
    (Eventually.of_forall fun p => hC) (fun z => tendsto_const_nhds) (fun p => ?_)
  · simpa [hρ1] using h
  · have h := mol_scale_int hK hKo hu (B := fun w => ρ (((p.1 : ℝ) + 1) • (p.2 - w)))
      (hρ.continuous.comp (by fun_prop)).continuousOn p
    simpa only [mol_s_inv] using h

/-- The residuals of the mollified functions converge locally uniformly to zero. -/
private theorem mol_resid {c : E d → E d} (hc : ContDiffOn ℝ 1 c (orthant d)) {ν : ℂ} {u : E d → ℂ}
    (hu : ContinuousOn u (orthant d))
    (hw : ∀ ζ : E d → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ orthant d →
      ∫ x, u x * ((∑ i, (pd i (pd i ζ) x / 2 - pd i (fun y => c y i * ζ y) x) : ℝ) : ℂ) =
        ν * ∫ x, u x * (ζ x : ℂ))
    {K : Set (E d)} (hK : IsCompact K) (hKo : K ⊆ orthant d) {ρ : E d → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ closedBall 0 1) {x₀ : E d} (hx : K ∈ 𝓝 x₀) :
    Tendsto (fun p : ℕ × E d => Res c ν (mol_V K u (mol_g ρ p.1)) p.2) (atTop ×ˢ 𝓝 x₀)
      (𝓝 0) := by
  have hρc : HasCompactSupport ρ := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport ρ) hρs
  have hx' : orthant d ∈ 𝓝 x₀ := mem_of_superset hx hKo
  have hci : ∀ i, ContDiffAt ℝ 1 (fun w => c w i) x₀ := fun i =>
    (contDiffOn_pi.1 hc i).contDiffAt hx'
  have hdc : ∀ i, ContinuousAt (pd i fun w => c w i) x₀ := fun i =>
    (mol_pd_c hc i).continuousAt hx'
  let B : ℕ × E d → E d → ℝ := fun p w => ∑ i, ((c p.2 i - c w i) *
    (((p.1 : ℝ) + 1) * pd i ρ (((p.1 : ℝ) + 1) • (p.2 - w))) +
      pd i (fun z => c z i) w * ρ (((p.1 : ℝ) + 1) • (p.2 - w)))
  let A : ℕ × E d → E d → ℝ := fun p z => ∑ i,
    (((p.1 : ℝ) + 1) * (c p.2 i - c (mol_s p z) i) * pd i ρ z +
      pd i (fun z => c z i) (mol_s p z) * ρ z)
  have hBA : ∀ p z, B p (mol_s p z) = A p z := fun p z => by
    simp only [A, B, mol_s_inv]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hBc : ∀ p, ContinuousOn (B p) K := fun p => by
    refine continuousOn_finsetSum _ fun i _ => ((continuousOn_const.sub
      ((contDiffOn_pi.1 hc i).continuousOn.mono hKo)).mul (continuousOn_const.mul ?_)).add
        (((mol_pd_c hc i).mono hKo).mul ?_)
    · exact ((mol_pd_smooth hρ i).continuous.comp (by fun_prop)).continuousOn
    · exact (hρ.continuous.comp (by fun_prop)).continuousOn
  have key : ∀ᶠ p : ℕ × E d in atTop ×ˢ 𝓝 x₀, ∫ z, A p z • K.indicator u (mol_s p z) =
      Res c ν (mol_V K u (mol_g ρ p.1)) p.2 := by
    filter_upwards [mol_ev hx] with p hp
    have hr : (p.1 : ℝ) + 1 ≠ 0 := by positivity
    rw [mol_res hc hu hw hK hKo (mol_g_smooth hρ p.1) (mol_g_supp hρc p.1)]
    · have h := mol_scale hK u (B p) p
      simp only [hBA] at h
      rw [← h]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [B, Finset.mul_sum, mol_g_pd hρ, mol_g]
      congr 2
      ext i
      ring
    · intro w h
      have h1 : tsupport (mol_g ρ p.1) ⊆ (fun x => ((p.1 : ℝ) + 1) • x) ⁻¹' closedBall 0 1 :=
        closure_minimal (fun x hx => hρs (subset_tsupport _ (right_ne_zero_of_mul hx)))
          (isClosed_closedBall.preimage (by fun_prop))
      simpa [mol_s, smul_smul, hr] using hp _ (h1 h)
  have hbd : ∀ i, ∃ C, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 x₀, ∀ z ∈ closedBall (0 : E d) 1,
      |((p.1 : ℝ) + 1) * (c p.2 i - c (mol_s p z) i) * pd i ρ z +
        pd i (fun z => c z i) (mol_s p z) * ρ z| ≤ C := fun i => by
    obtain ⟨C1, h1⟩ := mol_bd (hci i)
    obtain ⟨C2, h2⟩ := (isCompact_closedBall (0 : E d) 1).exists_bound_of_continuousOn
      (mol_pd_smooth hρ i).continuous.continuousOn
    obtain ⟨C3, h3⟩ := (isCompact_closedBall (0 : E d) 1).exists_bound_of_continuousOn
      hρ.continuous.continuousOn
    refine ⟨C1 * C2 + (|pd i (fun w => c w i) x₀| + 1) * C3, ?_⟩
    filter_upwards [h1, mol_ev ((hdc i).abs.tendsto.eventually_le_const (lt_add_one _))]
      with p h4 h5 z hz
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (pd i _ _)]
    exact add_le_add (mul_le_mul (h4 z hz) (h2 z hz) (abs_nonneg _)
      ((abs_nonneg _).trans (h4 z hz))) (mul_le_mul (h5 z hz) (h3 z hz) (abs_nonneg _)
        (by positivity))
  choose C hC using hbd
  have h := mol_dct (A := A) (C := ∑ i, C i) (A₀ := fun z => ∑ i,
    (fderiv ℝ (fun w => c w i) x₀ z * pd i ρ z +
      fderiv ℝ (fun w => c w i) x₀ (Pi.single i 1) * ρ z)) hKo hu hx ?_ ?_ ?_ ?_
  · refine Tendsto.congr' key ?_
    rwa [integral_finsetSum, Finset.sum_eq_zero fun i _ => mol_ibp hρ hρc i _, zero_smul] at h
    intro i _
    exact ((ContinuousLinearMap.continuous _).mul (mol_pd_smooth hρ i).continuous
      |>.integrable_of_hasCompactSupport (mol_pd_supp hρc i).mul_left).add
        ((hρ.continuous.integrable_of_hasCompactSupport hρc).const_mul _)
  · intro p z hz
    have h1 : z ∉ tsupport ρ := fun h => hz (hρs h)
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [image_eq_zero_of_notMem_tsupport h1, pd, fderiv_of_notMem_tsupport ℝ h1]
    simp
  · filter_upwards [eventually_all.2 hC] with p hp z hz
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hp i z hz)
  · exact fun z => tendsto_finsetSum _ fun i _ => ((mol_lim (hci i) z).mul_const _).add
      (((hdc i).tendsto.comp (mol_tend x₀ z)).mul_const _)
  · intro p
    simpa only [hBA] using mol_scale_int hK hKo hu (hBc p) p

/-- Mollification of a weak solution. -/
private theorem moll {c : E d → E d} (hc : ContDiffOn ℝ 1 c (orthant d)) {ν : ℂ} {u : E d → ℂ}
    (hu : ContinuousOn u (orthant d))
    (hw : ∀ ζ : E d → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ orthant d →
      ∫ x, u x * ((∑ i, (pd i (pd i ζ) x / 2 - pd i (fun y => c y i * ζ y) x) : ℝ) : ℂ) =
        ν * ∫ x, u x * (ζ x : ℂ)) : Appr c ν u := by
  intro a b ha
  let f : ContDiffBump (0 : E d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hρ : ContDiff ℝ ∞ (f.normed volume) := f.contDiff_normed
  have hρs : tsupport (f.normed volume) ⊆ closedBall 0 1 := f.tsupport_normed_eq.subset
  have hK : IsCompact (Icc (fun i => a i / 2) fun i => b i + 1) := isCompact_Icc
  have hKo : Icc (fun i => a i / 2) (fun i => b i + 1) ⊆ orthant d := fun x hx i =>
    (half_pos (ha i)).trans_le (hx.1 i)
  have hx : ∀ x ∈ Icc a b, Icc (fun i => a i / 2) (fun i => b i + 1) ∈ 𝓝 x := fun x hx =>
    pi_Icc_mem_nhds (fun i => (half_lt_self (ha i)).trans_le (hx.1 i))
      fun i => (hx.2 i).trans_lt (lt_add_one _)
  refine ⟨fun j => mol_V (Icc (fun i => a i / 2) fun i => b i + 1) u (mol_g (f.normed volume) j),
    fun j => (mol_g_supp f.hasCompactSupport_normed j).contDiff_convolution_right _
      (mol_loc hK hKo hu) (mol_g_smooth hρ j), ?_, ?_⟩ <;>
    rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
      tendstoLocallyUniformlyOn_iff_forall_tendsto] <;> intro x hxm
  · have h1 := (hu.continuousAt (mem_of_superset (hx x hxm) hKo)).tendsto.comp
      (tendsto_snd (f := (atTop : Filter ℕ)))
    exact ((h1.prodMk_nhds (mol_conv hK hKo hu hρ hρs f.integral_normed (hx x hxm))).mono_left
      (prod_mono_right _ nhdsWithin_le_nhds)).mono_right (nhds_le_uniformity _)
  · exact (((tendsto_const_nhds (x := (0 : ℂ))).prodMk_nhds
      (mol_resid hc hu hw hK hKo hρ hρs (hx x hxm))).mono_left
        (prod_mono_right _ nhdsWithin_le_nhds)).mono_right (nhds_le_uniformity _)

end

section

/-! Caccioppoli inequality for smooth functions with a small residual. -/

variable {d : ℕ}

private theorem fla_pd_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E d → F}
    (hf : ContDiff ℝ ∞ f) (i : Fin d) : ContDiff ℝ ∞ (pd i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem fla_pd_supp {f : E d → ℝ} (hf : HasCompactSupport f) (i : Fin d) :
    HasCompactSupport (pd i f) := hf.fderiv_apply (𝕜 := ℝ) _

private theorem fla_ibp {f g : E d → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (i : Fin d) : ∫ x, f x * pd i g x = -∫ x, pd i f x * g x := by
  have h1 := fla_pd_smooth hf i
  have h2 := fla_pd_smooth hg i
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((h1.continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (fla_pd_supp hs i).mul_right)
    ((hf.continuous.mul h2.continuous).integrable_of_hasCompactSupport hs.mul_right)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hs.mul_right)
    (fun x _ => (hf.differentiable (by simp)).differentiableAt)
    (fun x _ => (hg.differentiable (by simp)).differentiableAt)

private theorem fla_pd_sq {U : E d → ℂ} (hU : ContDiff ℝ ∞ U) (i : Fin d) :
    pd i (fun x => ‖U x‖ ^ 2) = fun x => 2 * inner ℝ (U x) (pd i U x) := by
  funext x
  have h := (hU.differentiable (by simp)).differentiableAt (x := x)
  simp only [pd, ← real_inner_self_eq_norm_sq]
  rw [fderiv_inner_apply ℝ h h, real_inner_comm (U x)]
  ring

private theorem fla_pd_pd_sq {U : E d → ℂ} (hU : ContDiff ℝ ∞ U) (i : Fin d) (x : E d) :
    pd i (pd i fun x => ‖U x‖ ^ 2) x =
      2 * (‖pd i U x‖ ^ 2 + inner ℝ (U x) (pd i (pd i U) x)) := by
  have h := (hU.differentiable (by simp)).differentiableAt (x := x)
  have h' := ((fla_pd_smooth hU i).differentiable (by simp)).differentiableAt (x := x)
  have e : fderiv ℝ (fun y => 2 * inner ℝ (U y) (pd i U y)) x (Pi.single i 1) =
      2 * fderiv ℝ (fun y => inner ℝ (U y) (pd i U y)) x (Pi.single i 1) := by
    rw [fderiv_const_mul (h.inner ℝ h')]; rfl
  rw [fla_pd_sq hU, pd, e, fderiv_inner_apply ℝ h h', ← real_inner_self_eq_norm_sq, add_comm]
  rfl

/-- Pointwise form of the Caccioppoli inequality. -/
private theorem fla_cacc_pt {c : E d → E d} {ν : ℂ} {U : E d → ℂ} {M ε : ℝ} {x : E d}
    (hM : ∀ i, |c x i| ≤ M) (hε : ‖Res c ν U x‖ ≤ ε) :
    -(4 * ‖ν‖ + 4 * d * M ^ 2 + 2) * ‖U x‖ ^ 2 - 2 * ε ^ 2 ≤
      (∑ i, ‖pd i U x‖ ^ 2) + 2 * ∑ i, inner ℝ (U x) (pd i (pd i U) x) := by
  have e : ∑ i, pd i (pd i U) x =
      (2 : ℝ) • (Res c ν U x + ν * U x - ∑ i, c x i • pd i U x) := by
    simp only [Res, Finset.sum_add_distrib, Complex.real_smul, ← Finset.sum_div]
    push_cast; ring
  rw [← inner_sum, e, inner_smul_right, inner_sub_right, inner_add_right, inner_sum]
  have h1 : -(‖U x‖ * ε) ≤ inner ℝ (U x) (Res c ν U x) :=
    (neg_le_neg (mul_le_mul_of_nonneg_left hε (norm_nonneg _))).trans
      (neg_le_of_abs_le (abs_real_inner_le_norm _ _))
  have h2 : -(‖ν‖ * ‖U x‖ ^ 2) ≤ inner ℝ (U x) (ν * U x) := by
    have := neg_le_of_abs_le (abs_real_inner_le_norm (U x) (ν * U x))
    rw [norm_mul] at this; linarith
  have h3 : ∑ i, inner ℝ (U x) (c x i • pd i U x) ≤
      ∑ i, (‖pd i U x‖ ^ 2 / 4 + M ^ 2 * ‖U x‖ ^ 2) := by
    refine Finset.sum_le_sum fun i _ => (real_inner_le_norm _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_right (hM i)
      (mul_nonneg (norm_nonneg (U x)) (norm_nonneg (pd i U x)))
    nlinarith [sq_nonneg (‖pd i U x‖ / 2 - M * ‖U x‖)]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h3
  nlinarith [sq_nonneg (‖U x‖ - ε)]

/-- Caccioppoli inequality with a cutoff `χ`, for a drift bounded by `M` and a residual bounded
by `ε` where `χ` does not vanish. -/
private theorem fla_cacc {c : E d → E d} {ν : ℂ} {U : E d → ℂ} (hU : ContDiff ℝ ∞ U) {χ : E d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (h0 : ∀ x, 0 ≤ χ x) {M ε : ℝ}
    (hM : ∀ x, χ x ≠ 0 → ∀ i, |c x i| ≤ M) (hε : ∀ x, χ x ≠ 0 → ‖Res c ν U x‖ ≤ ε) :
    ∫ x, χ x * ∑ i, ‖pd i U x‖ ^ 2 ≤
      (∫ x, ((∑ i, pd i (pd i χ) x) + (4 * ‖ν‖ + 4 * d * M ^ 2 + 2) * χ x) * ‖U x‖ ^ 2) +
        2 * ε ^ 2 * ∫ x, χ x := by
  have hw : ContDiff ℝ ∞ fun x => ‖U x‖ ^ 2 := hU.norm_sq ℝ
  have c1 := fun i => (fla_pd_smooth hU i).continuous
  have c2 := fun i => (fla_pd_smooth (fla_pd_smooth hU i) i).continuous
  have c3 := fun i => (fla_pd_smooth (fla_pd_smooth hχ i) i).continuous
  have c4 := hχ.continuous
  have c5 := hU.continuous
  have I1 : ∀ i, Integrable fun x => pd i (pd i χ) x * ‖U x‖ ^ 2 := fun i =>
    ((c3 i).mul hw.continuous).integrable_of_hasCompactSupport
      (fla_pd_supp (fla_pd_supp hs i) i).mul_right
  have I2 : ∀ g : E d → ℝ, Continuous g → Integrable fun x => χ x * g x := fun g hg =>
    (c4.mul hg).integrable_of_hasCompactSupport hs.mul_right
  have key : ∫ x, (∑ i, pd i (pd i χ) x) * ‖U x‖ ^ 2 =
      ∫ x, χ x * (2 * ((∑ i, ‖pd i U x‖ ^ 2) + ∑ i, inner ℝ (U x) (pd i (pd i U) x))) := by
    simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum, ← fla_pd_pd_sq hU]
    rw [integral_finsetSum _ fun i _ => I1 i, integral_finsetSum _ fun i _ =>
      I2 _ (fla_pd_smooth (fla_pd_smooth hw i) i).continuous]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fla_ibp hχ hs (fla_pd_smooth hw i), ← neg_eq_iff_eq_neg.2
      (fla_ibp (fla_pd_smooth hχ i) (fla_pd_supp hs i) hw i)]
  have J1 : Integrable fun x => (∑ i, pd i (pd i χ) x) * ‖U x‖ ^ 2 := by
    simp_rw [Finset.sum_mul]; exact integrable_finsetSum _ fun i _ => I1 i
  have J2 := (I2 (fun x => ‖U x‖ ^ 2) hw.continuous).const_mul (4 * ‖ν‖ + 4 * d * M ^ 2 + 2)
  have J3 := c4.integrable_of_hasCompactSupport (μ := volume) hs
  have e : ∀ x, ((∑ i, pd i (pd i χ) x) + (4 * ‖ν‖ + 4 * d * M ^ 2 + 2) * χ x) * ‖U x‖ ^ 2 =
      (∑ i, pd i (pd i χ) x) * ‖U x‖ ^ 2 +
        (4 * ‖ν‖ + 4 * d * M ^ 2 + 2) * (χ x * ‖U x‖ ^ 2) := fun x => by ring
  simp_rw [e]
  have J4 := I2 (fun x => ∑ i, ‖pd i U x‖ ^ 2) (by fun_prop)
  have J5 := (I2 (fun x => 2 * ((∑ i, ‖pd i U x‖ ^ 2) +
    ∑ i, inner ℝ (U x) (pd i (pd i U) x))) (by fun_prop)).add J2
  rw [integral_add J1 J2, key, ← integral_const_mul, ← integral_add (I2 _ (by fun_prop)) J2]
  refine (integral_mono J4 (J5.add (J3.const_mul (2 * ε ^ 2))) fun x => ?_).trans_eq
    (integral_add J5 (J3.const_mul _))
  by_cases hx : χ x = 0
  · simp [hx]
  · have := mul_le_mul_of_nonneg_left (fla_cacc_pt (hM x hx) (hε x hx)) (h0 x)
    simp only [Pi.add_apply]
    linarith

end

section

/-! Unique continuation, part 1: the Euclidean length, partial derivatives, cutoffs, weights. -/

variable {d : ℕ}

private theorem uco_nr_cont : Continuous (nr : E d → ℝ) := by unfold nr; fun_prop

private theorem uco_nr_nonneg (x : E d) : 0 ≤ nr x := Real.sqrt_nonneg _

private theorem uco_abs_le (x : E d) (i : Fin d) : |x i| ≤ nr x :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i))

private theorem uco_norm_le (x : E d) : ‖x‖ ≤ nr x :=
  (pi_norm_le_iff_of_nonneg (uco_nr_nonneg x)).2 fun i => uco_abs_le x i

private theorem uco_nr_smul {s : ℝ} (hs : 0 ≤ s) (x : E d) : nr (s • x) = s * nr x := by
  simp only [nr, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]

private theorem uco_nr_zero : nr (0 : E d) = 0 := by simp [nr]

private theorem uco_supp {F : Type*} [Zero F] {f : E d → F} {ρ : ℝ} (h : ∀ y, ρ < nr y → f y = 0) :
    HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E d) ρ) fun x hx => h x <| by
    have := uco_norm_le x
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    linarith

section pd
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem uco_pd_congr {f g : E d → F} {x : E d} (h : f =ᶠ[𝓝 x] g) (i : Fin d) :
    pd i f =ᶠ[𝓝 x] pd i g := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  simp only [pd, hy.fderiv_eq]

private theorem uco_pd_const (i : Fin d) (a : F) : pd i (fun _ : E d => a) = 0 := by
  ext x; simp [pd]

private theorem uco_pd_smul {η : E d → ℝ} {U : E d → F} (hη : ContDiff ℝ ∞ η) (hU : ContDiff ℝ ∞ U)
    (i : Fin d) : pd i (fun y => η y • U y) = fun y => η y • pd i U y + pd i η y • U y := by
  ext x
  simp only [pd]
  rw [fderiv_fun_smul (hη.differentiable (by simp) x) (hU.differentiable (by simp) x)]
  simp

private theorem uco_pd_add {f g : E d → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin d) : pd i (fun y => f y + g y) = fun y => pd i f y + pd i g y := by
  ext x
  simp only [pd]
  rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp

private theorem uco_pd2_smul {η : E d → ℝ} {U : E d → F} (hη : ContDiff ℝ ∞ η) (hU : ContDiff ℝ ∞ U)
    (i : Fin d) (y : E d) : pd i (pd i (fun y => η y • U y)) y =
      η y • pd i (pd i U) y + (2 : ℝ) • pd i η y • pd i U y + pd i (pd i η) y • U y := by
  rw [uco_pd_smul hη hU, uco_pd_add (f := fun y => η y • pd i U y)
    (g := fun y => pd i η y • U y) (hη.smul (fla_pd_smooth hU i))
    ((fla_pd_smooth hη i).smul hU), uco_pd_smul hη (fla_pd_smooth hU i),
    uco_pd_smul (fla_pd_smooth hη i) hU]
  module

private theorem uco_pd_scale (f : E d → F) (t : ℝ) (i : Fin d) :
    pd i (fun y => f (t • y)) = fun y => t • pd i f (t • y) := by
  ext x
  simp only [pd, fderiv_comp_smul]
  rfl

private theorem uco_pd_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {f : E d → F} (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    pd i (fun y => L (f y)) = fun y => L (pd i f y) := by
  ext x
  have := (L.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  simp only [pd]
  erw [this]
  rfl

end pd

/-- A smooth radial bump, one on the unit ball and zero off the ball of radius two. -/
private def uco_K (x : E d) : ℝ := Real.smoothTransition (2 - ∑ i, x i ^ 2)

private theorem uco_K_smooth : ContDiff ℝ ∞ (uco_K : E d → ℝ) := by
  unfold uco_K
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem uco_nr_sq (x : E d) : nr x ^ 2 = ∑ i, x i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem uco_K_one {x : E d} (h : nr x ≤ 1) : uco_K x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [← uco_nr_sq]; nlinarith [uco_nr_nonneg x]

private theorem uco_K_zero {x : E d} (h : 3 / 2 ≤ nr x) : uco_K x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [← uco_nr_sq]; nlinarith [uco_nr_nonneg x]

private theorem uco_K_mem (x : E d) : 0 ≤ uco_K x ∧ uco_K x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Scale invariant bounds of the derivatives of the bump. -/
private theorem uco_K_bound (d : ℕ) : ∃ G : ℝ, 0 ≤ G ∧ ∀ (x : E d) (i : Fin d),
    |pd i (pd i uco_K) x| ≤ G ∧ nr x * |pd i uco_K x| ≤ G ∧
      nr x ^ 2 * |pd i (pd i uco_K) x| ≤ G := by
  have hs : HasCompactSupport (uco_K : E d → ℝ) := uco_supp (ρ := 3 / 2) fun _ hy =>
    uco_K_zero hy.le
  have h1 := fun i : Fin d => fla_pd_smooth (d := d) uco_K_smooth i
  have hs1 : ∀ i : Fin d, HasCompactSupport (pd i (uco_K : E d → ℝ)) := fun i =>
    fla_pd_supp hs i
  have hs2 : ∀ i : Fin d, HasCompactSupport (pd i (pd i (uco_K : E d → ℝ))) := fun i =>
    fla_pd_supp (hs1 i) i
  choose A hA using fun i => (hs2 i).exists_bound_of_continuous
    (fla_pd_smooth (h1 i) i).continuous
  choose B hB using fun i => ((hs1 i).mul_left (f := nr)).exists_bound_of_continuous
    (uco_nr_cont.mul (h1 i).continuous)
  choose D hD using fun i => ((hs2 i).mul_left (f := fun x => nr x ^ 2)).exists_bound_of_continuous
    ((uco_nr_cont.pow 2).mul (fla_pd_smooth (h1 i) i).continuous)
  have hA0 := fun i => (norm_nonneg _).trans (hA i 0)
  have hB0 := fun i => (norm_nonneg _).trans (hB i 0)
  have hD0 := fun i => (norm_nonneg _).trans (hD i 0)
  have hle : ∀ i, A i + B i + D i ≤ ∑ i, (A i + B i + D i) := fun i =>
    Finset.single_le_sum (f := fun i => A i + B i + D i)
      (fun i _ => by linarith [hA0 i, hB0 i, hD0 i]) (Finset.mem_univ i)
  refine ⟨∑ i, (A i + B i + D i), Finset.sum_nonneg fun i _ => by
    linarith [hA0 i, hB0 i, hD0 i], fun x i => ⟨?_, ?_, ?_⟩⟩
  · have := hA i x
    rw [Real.norm_eq_abs] at this
    linarith [hle i, hB0 i, hD0 i]
  · have := hB i x
    simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg (uco_nr_nonneg x)] at this
    linarith [hle i, hA0 i, hD0 i]
  · have := hD i x
    simp only [Pi.mul_apply, norm_mul, norm_pow, Real.norm_eq_abs,
      abs_of_nonneg (uco_nr_nonneg x)] at this
    linarith [hle i, hA0 i, hB0 i]

/-- The bump at scale `ρ`. -/
private def uco_chi (ρ : ℝ) (x : E d) : ℝ := uco_K (ρ⁻¹ • x)

private theorem uco_chi_smooth (ρ : ℝ) : ContDiff ℝ ∞ (uco_chi ρ : E d → ℝ) := by
  unfold uco_chi
  exact uco_K_smooth.comp (by fun_prop)

private theorem uco_chi_one {ρ : ℝ} (hρ : 0 < ρ) {x : E d} (h : nr x ≤ ρ) : uco_chi ρ x = 1 := by
  refine uco_K_one ?_
  rw [uco_nr_smul (by positivity), inv_mul_le_iff₀ hρ]; linarith

private theorem uco_chi_zero {ρ : ℝ} (hρ : 0 < ρ) {x : E d} (h : 3 / 2 * ρ ≤ nr x) :
    uco_chi ρ x = 0 := by
  refine uco_K_zero ?_
  rw [uco_nr_smul (by positivity), le_inv_mul_iff₀ hρ]; linarith

private theorem uco_chi_supp {ρ : ℝ} (hρ : 0 < ρ) : HasCompactSupport (uco_chi ρ : E d → ℝ) :=
  uco_supp (ρ := 3 / 2 * ρ) fun _ hy => uco_chi_zero hρ hy.le

/-- The cutoff of an annulus. -/
private def uco_eta (s R : ℝ) (x : E d) : ℝ := (1 - uco_chi s x) * uco_chi R x

private theorem uco_eta_smooth (s R : ℝ) : ContDiff ℝ ∞ (uco_eta s R : E d → ℝ) :=
  (contDiff_const.sub (uco_chi_smooth s)).mul (uco_chi_smooth R)

private theorem uco_chi_bound (d : ℕ) : ∃ G : ℝ, 0 ≤ G ∧ ∀ ρ : ℝ, 0 < ρ → ∀ (x : E d) (i : Fin d),
    ρ ^ 2 * |pd i (pd i (uco_chi ρ)) x| ≤ G ∧ nr x * |pd i (uco_chi ρ) x| ≤ G ∧
      nr x ^ 2 * |pd i (pd i (uco_chi ρ)) x| ≤ G := by
  obtain ⟨G, hG, h⟩ := uco_K_bound d
  refine ⟨G, hG, fun ρ hρ x i => ?_⟩
  have e1 : pd i (uco_chi ρ) = fun y : E d => ρ⁻¹ • pd i uco_K (ρ⁻¹ • y) :=
    uco_pd_scale uco_K ρ⁻¹ i
  have e2 : pd i (pd i (uco_chi ρ)) x = ρ⁻¹ • ρ⁻¹ • pd i (pd i uco_K) (ρ⁻¹ • x) := by
    have := uco_pd_scale (pd i (uco_K : E d → ℝ)) ρ⁻¹ i
    rw [e1]
    have h3 := uco_pd_clm (ρ⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      ((fla_pd_smooth uco_K_smooth i).comp (contDiff_const_smul (n := ∞) ρ⁻¹)) i
    refine (congrFun h3 x).trans ?_
    simp only [Function.comp_def, this]
    rfl
  obtain ⟨h1, h2, h3⟩ := h (ρ⁻¹ • x) i
  rw [uco_nr_smul (by positivity)] at h2 h3
  have hi : 0 < ρ⁻¹ := by positivity
  rw [e2]
  simp only [e1, smul_eq_mul, abs_mul, abs_of_pos hi]
  refine ⟨?_, ?_, ?_⟩
  · refine le_of_eq_of_le ?_ h1
    field_simp
  · linarith
  · refine le_of_eq_of_le ?_ h3
    ring

private theorem uco_eta_bound (d : ℕ) : ∃ G : ℝ, 0 ≤ G ∧ ∀ s R : ℝ, 0 < s → 0 < R →
    ∀ (x : E d) (i : Fin d), nr x * |pd i (uco_eta s R) x| ≤ G ∧
      nr x ^ 2 * |pd i (pd i (uco_eta s R)) x| ≤ G := by
  obtain ⟨G, hG, h⟩ := uco_chi_bound d
  refine ⟨2 * G + 2 * G ^ 2, by positivity, fun s R hs hR x i => ?_⟩
  have h1s : ContDiff ℝ ∞ (fun x : E d => 1 - uco_chi s x) := contDiff_const.sub (uco_chi_smooth s)
  have e1 : pd i (fun x : E d => 1 - uco_chi s x) = fun x => (-1 : ℝ) • pd i (uco_chi s) x := by
    ext x; simp [pd, fderiv_const_sub]
  have e2 : pd i (pd i (fun x : E d => 1 - uco_chi s x)) x = - pd i (pd i (uco_chi s)) x := by
    rw [e1]; simp only [neg_smul, one_smul]; simp only [pd, fderiv_fun_neg]; rfl
  have a1 := congrFun (uco_pd_smul h1s (uco_chi_smooth R) i) x
  have a2 := uco_pd2_smul h1s (uco_chi_smooth R) i x
  rw [e2] at a2
  rw [e1] at a1 a2
  have e3 : (uco_eta s R : E d → ℝ) = fun y => (1 - uco_chi s y) • uco_chi R y := rfl
  rw [e3, a1, a2]
  obtain ⟨-, b1, b2⟩ := h s hs x i
  obtain ⟨-, c1, c2⟩ := h R hR x i
  have hn := uco_nr_nonneg x
  have k1 : |1 - uco_chi s x| ≤ 1 := by
    have := uco_K_mem (s⁻¹ • x); unfold uco_chi; rw [abs_le]; constructor <;> linarith
  have k2 : |uco_chi R x| ≤ 1 := by
    have := uco_K_mem (R⁻¹ • x); unfold uco_chi; rw [abs_le]; constructor <;> linarith
  simp only [smul_eq_mul]
  generalize pd i (uco_chi s) x = p at *
  generalize pd i (uco_chi R) x = q at *
  generalize pd i (pd i (uco_chi s)) x = p' at *
  generalize pd i (pd i (uco_chi R)) x = q' at *
  generalize 1 - uco_chi s x = u at *
  generalize uco_chi R x = v at *
  generalize nr x = n at *
  constructor
  · calc n * |u * q + -1 * p * v| ≤ n * (|u| * |q| + |p| * |v|) := by
          gcongr
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          simp [abs_mul]
      _ = |u| * (n * |q|) + (n * |p|) * |v| := by ring
      _ ≤ 1 * G + G * 1 := by gcongr
      _ ≤ _ := by nlinarith
  · calc n ^ 2 * |u * q' + 2 * (-1 * p * q) + -p' * v|
        ≤ n ^ 2 * (|u| * |q'| + 2 * (|p| * |q|) + |p'| * |v|) := by
          gcongr
          refine (abs_add_three _ _ _).trans (le_of_eq ?_)
          simp [abs_mul]
      _ = |u| * (n ^ 2 * |q'|) + 2 * ((n * |p|) * (n * |q|)) + (n ^ 2 * |p'|) * |v| := by ring
      _ ≤ 1 * G + 2 * (G * G) + G * 1 := by gcongr
      _ ≤ _ := by nlinarith

/-- The radial weight of the Carleman inequality. -/
private def uco_w (d : ℕ) (τ r : ℝ) : ℝ := Real.exp (2 * τ * r) * r ^ (-2 * τ - d)

private theorem uco_w_pos (τ : ℝ) {r : ℝ} (hr : 0 < r) : 0 < uco_w d τ r :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hr _)

private theorem uco_w_anti {τ r r' : ℝ} (hd : 0 < d) (hτ : 0 ≤ τ) (hr : 0 < r) (h : r ≤ r')
    (h1 : r' ≤ 1) : uco_w d τ r' ≤ uco_w d τ r ∧ r' * uco_w d τ r' ≤ r * uco_w d τ r := by
  have hr' := hr.trans_le h
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hl : r' - r ≤ Real.log r' - Real.log r := by
    have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hr' hr)
    rw [Real.log_div hr'.ne' hr.ne', inv_div] at h2
    refine le_trans ?_ h2
    rw [one_sub_div hr'.ne', le_div_iff₀ hr']
    nlinarith
  have hl0 : Real.log r ≤ Real.log r' := Real.log_le_log hr h
  have h3 := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 2 * τ)
  constructor
  · simp only [uco_w, Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hr', ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  · have e : ∀ {x : ℝ}, 0 < x → x * uco_w d τ x =
        Real.exp (Real.log x + (2 * τ * x + Real.log x * (-2 * τ - d))) := by
      intro x hx
      rw [Real.exp_add, Real.exp_log hx, uco_w, Real.rpow_def_of_pos hx, ← Real.exp_add]
    rw [e hr, e hr']
    refine Real.exp_le_exp.2 ?_
    nlinarith

private theorem uco_w_cont (τ : ℝ) {x : E d} (hx : 0 < nr x) :
    ContinuousAt (fun y : E d => uco_w d τ (nr y)) x := by
  unfold uco_w
  have := (uco_nr_cont (d := d)).continuousAt (x := x)
  exact ((continuousAt_const.mul this).rexp).mul (this.rpow_const (Or.inl hx.ne'))

/-- The weight is harmless on functions that vanish near the origin. -/
private theorem uco_w_int (τ : ℝ) {f : E d → ℝ} (hf : Continuous f) {s ρ : ℝ} (hs : 0 < s)
    (h1 : ∀ y, nr y < s → f y = 0) (h2 : ∀ y, ρ < nr y → f y = 0) :
    Integrable fun y => uco_w d τ (nr y) * f y := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (uco_supp (ρ := ρ) fun y hy => by
    rw [h2 y hy, mul_zero])
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases (uco_nr_nonneg x).eq_or_lt with h | h
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [(isOpen_lt uco_nr_cont continuous_const).mem_nhds
      (show nr x < s by rw [← h]; exact hs)] with y hy
    rw [h1 y hy, mul_zero]
  · exact (uco_w_cont τ h).mul hf.continuousAt

end

section

variable {d : ℕ}

/-- Derivative along the linear vector field `A`. -/
private def car_D (A : E d →L[ℝ] E d) (f : E d → ℝ) (x : E d) : ℝ := fderiv ℝ f x (A x)

/-- Generator of the rotations in the plane of the coordinates `i` and `j`. -/
private def car_A (i j : Fin d) : E d →L[ℝ] E d :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).smulRight (Pi.single j 1) -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).smulRight (Pi.single i 1)

/-- `f` is differentiable at `x` with derivative `f'` along `A`. -/
private def car_H (A : E d →L[ℝ] E d) (f : E d → ℝ) (f' : ℝ) (x : E d) : Prop :=
  DifferentiableAt ℝ f x ∧ car_D A f x = f'

private theorem car_A_apply (i j : Fin d) (x : E d) :
    car_A i j x = x i • Pi.single j 1 - x j • Pi.single i 1 := rfl

section rules

variable {A : E d →L[ℝ] E d} {f g : E d → ℝ} {f' g' : ℝ} {x : E d}

private theorem car_H.add (hf : car_H A f f' x) (hg : car_H A g g' x) :
    car_H A (fun y => f y + g y) (f' + g') x := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [← hf.2, ← hg.2, car_D, fderiv_fun_add hf.1 hg.1]; rfl

private theorem car_H.mul (hf : car_H A f f' x) (hg : car_H A g g' x) :
    car_H A (fun y => f y * g y) (f' * g x + f x * g') x := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  rw [← hf.2, ← hg.2, car_D, fderiv_fun_mul hf.1 hg.1]
  simp [car_D]; ring

private theorem car_H.comp {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' (f x)) (hf : car_H A f f' x) :
    car_H A (fun y => φ (f y)) (φ' * f') x := by
  have h := hφ.comp_hasFDerivAt x hf.1.hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  rw [← hf.2, car_D, show (fun y => φ (f y)) = φ ∘ f from rfl, h.fderiv]
  simp [car_D]

end rules

private theorem car_nr_smooth {x : E d} (hx : 0 < nr x) : ContDiffAt ℝ ∞ (nr (d := d)) x := by
  have h : ContDiffAt ℝ ∞ (fun x : E d => ∑ i, x i ^ 2) x := by fun_prop
  exact h.sqrt (Real.sqrt_pos.1 hx).ne'

private theorem car_nr_sq (x : E d) : nr x ^ 2 = ∑ i, x i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i))

private theorem car_nr_D (A : E d →L[ℝ] E d) {x : E d} (hx : 0 < nr x) :
    car_H A nr ((∑ i, x i * A x i) / nr x) x := by
  have hd := (car_nr_smooth hx).differentiableAt (by simp)
  refine ⟨hd, ?_⟩
  have h1 := ((car_H.mul (A := A) ⟨hd, rfl⟩ ⟨hd, rfl⟩).2 : _ = _)
  have h2 : (fun y : E d => nr y * nr y) = fun y => ∑ i, y i ^ 2 := by
    funext y; rw [← car_nr_sq, sq]
  have h3 : HasFDerivAt (fun y : E d => ∑ i, y i ^ 2)
      (∑ i, (2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    simpa using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt
      (x := x)).pow 2
  rw [h2, car_D, h3.fderiv] at h1
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at h1
  rw [eq_div_iff hx.ne']
  linarith

private theorem car_nr_X {x : E d} (hx : 0 < nr x) : car_H (.id ℝ (E d)) nr (nr x) x := by
  have h := car_nr_D (.id ℝ (E d)) hx
  have h2 : (∑ i, x i * (ContinuousLinearMap.id ℝ (E d)) x i) / nr x = nr x := by
    rw [div_eq_iff hx.ne', ← sq, car_nr_sq]; simp [sq]
  rwa [h2] at h

private theorem car_nr_W (i j : Fin d) {x : E d} (hx : 0 < nr x) : car_H (car_A i j) nr 0 x := by
  have h := car_nr_D (car_A i j) hx
  have h2 : ∑ k, x k * car_A i j x k = 0 := by
    simp [car_A_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_comm]
  rwa [h2, zero_div] at h

/-- Smooth functions supported in `K`. -/
private structure car_T (K : Set (E d)) (f : E d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  supp : tsupport f ⊆ K

section space

variable {K : Set (E d)} {f g : E d → ℝ}

private theorem car_T.zero (hf : car_T K f) {x : E d} (hx : x ∉ K) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hf.supp h)

private theorem car_T.H (hf : car_T K f) (A : E d →L[ℝ] E d) (x : E d) : car_H A f (car_D A f x)
    x :=
  ⟨hf.smooth.differentiable (by simp) x, rfl⟩

private theorem car_T.D (hf : car_T K f) (A : E d →L[ℝ] E d) : car_T K (car_D A f) := by
  constructor
  · exact (hf.smooth.fderiv_right (m := ∞) (by simp)).clm_apply A.contDiff
  · refine (closure_mono fun x hx => ?_).trans ((tsupport_fderiv_subset ℝ).trans hf.supp)
    contrapose hx
    simp only [Function.mem_support, not_not] at hx ⊢
    simp [car_D, hx]

private theorem car_T.pd (hf : car_T K f) (i : Fin d) : car_T K (pd i f) := by
  refine ⟨(hf.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, ?_⟩
  refine (closure_mono fun x hx => ?_).trans ((tsupport_fderiv_subset ℝ).trans hf.supp)
  contrapose hx
  simp only [Function.mem_support, not_not] at hx ⊢
  simp [_root_.Domains.Biology.AbsorbedDiffusionUniqueQSD.pd, hx]

private theorem car_T.smul (hf : car_T K f) (hK : K ⊆ {x | 0 < nr x}) {a : E d → ℝ}
    (ha : ∀ x, 0 < nr x → ContDiffAt ℝ ∞ a x) : car_T K fun x => a x * f x := by
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, (tsupport_mul_subset_right).trans hf.supp⟩
  by_cases hx : x ∈ tsupport f
  · exact (ha x (hK (hf.supp hx))).mul hf.smooth.contDiffAt
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    simp [hy]

private theorem car_T.mul (hf : car_T K f) (hg : car_T K g) : car_T K fun x => f x * g x :=
  ⟨hf.smooth.mul hg.smooth, (tsupport_mul_subset_right).trans hg.supp⟩

private theorem car_T.add (hf : car_T K f) (hg : car_T K g) : car_T K fun x => f x + g x :=
  ⟨hf.smooth.add hg.smooth, (tsupport_add _ _).trans (union_subset hf.supp hg.supp)⟩

private theorem car_T.int (hf : car_T K f) (hK : IsCompact K) : Integrable f :=
  hf.smooth.continuous.integrable_of_hasCompactSupport
    (hK.of_isClosed_subset (isClosed_tsupport f) hf.supp)

private theorem car_D_D (hf : car_T K f) (B C : E d →L[ℝ] E d) (x : E d) : car_D B (car_D C f) x =
    fderiv ℝ (fderiv ℝ f) x (B x) (C x) + fderiv ℝ f x (C (B x)) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  unfold car_D
  rw [fderiv_clm_apply h1 C.differentiableAt]
  simp [add_comm]

private theorem car_D_comm (hf : car_T K f) (A : E d →L[ℝ] E d) (x : E d) :
    car_D (.id ℝ (E d)) (car_D A f) x = car_D A (car_D (.id ℝ (E d)) f) x := by
  rw [car_D_D hf, car_D_D hf]
  have h3 := (hf.smooth.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  simp [h3.eq x (A x)]

private theorem car_int_coord (hf : car_T K f) (hK : IsCompact K) (i j : Fin d) :
    Integrable (fun x => x i * pd j f x) ∧
    ∫ x, x i * pd j f x = -(Pi.single j 1 : E d) i * ∫ x, f x := by
  have hD := hf.pd j
  have hc (g : E d → ℝ) (hg : car_T K g) : car_T K fun x => x i * g x :=
    ⟨ContDiff.mul (by fun_prop) hg.smooth, (tsupport_mul_subset_right).trans hg.supp⟩
  have h1 (x : E d) : fderiv ℝ (fun x : E d => x i) x (Pi.single j 1) =
      (Pi.single j 1 : E d) i := by
    rw [show (fun x : E d => x i) =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i from rfl,
      ContinuousLinearMap.fderiv]; rfl
  refine ⟨(hc _ hD).int hK, ?_⟩
  unfold pd
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := fun x : E d => x i)]
  · simp_rw [h1]
    rw [integral_const_mul, neg_mul]
  · simp_rw [h1]
    exact (hf.int hK).const_mul _
  · exact (hc _ hD).int hK
  · exact (hc _ hf).int hK
  · exact fun x _ => (differentiable_apply i) x
  · exact fun x _ => hf.smooth.differentiable (by simp) x

private theorem car_D_X (f : E d → ℝ) (x : E d) :
    car_D (.id ℝ (E d)) f x = ∑ i, x i * pd i f x := by
  have h : x = ∑ i, x i • (Pi.single i 1 : E d) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  unfold car_D pd
  conv_lhs => rw [ContinuousLinearMap.id_apply]; arg 2; rw [h]
  simp

private theorem car_D_W (i j : Fin d) (f : E d → ℝ) (x : E d) : car_D (car_A i j) f x =
    x i * pd j f x - x j * pd i f x := by
  simp [car_D, car_A_apply, pd]

private theorem car_int_X (hf : car_T K f) (hK : IsCompact K) :
    ∫ x, car_D (.id ℝ (E d)) f x = -d * ∫ x, f x := by
  simp_rw [car_D_X]
  rw [integral_finsetSum _ fun i _ => (car_int_coord hf hK i i).1]
  simp [(car_int_coord hf hK _ _).2]

private theorem car_int_W (hf : car_T K f) (hK : IsCompact K) (i j : Fin d) :
    ∫ x, car_D (car_A i j) f x = 0 := by
  simp_rw [car_D_W]
  rw [integral_sub (car_int_coord hf hK i j).1 (car_int_coord hf hK j i).1,
    (car_int_coord hf hK _ _).2, (car_int_coord hf hK _ _).2]
  simp [Pi.single_apply, eq_comm]

private theorem car_rpow_smooth (s : ℝ) {x : E d} (hx : 0 < nr x) :
    ContDiffAt ℝ ∞ (fun x : E d => nr x ^ s) x :=
  (car_nr_smooth hx).rpow_const_of_ne hx.ne'

/-- The weight `|x| ^ (-d)` makes `x · ∇` divergence free. -/
private theorem car_wint_X (hf : car_T K f) (hK : IsCompact K) (hK0 : K ⊆ {x | 0 < nr x}) :
    ∫ x, nr x ^ (-d : ℝ) * car_D (.id ℝ (E d)) f x = 0 := by
  have h1 := hf.smul hK0 fun x hx => car_rpow_smooth (-d : ℝ) hx
  have h2 := (hf.D (.id ℝ (E d))).smul hK0 fun x hx => car_rpow_smooth (-d : ℝ) hx
  have h3 := car_int_X h1 hK
  have h4 (x : E d) : car_D (.id ℝ (E d)) (fun x => nr x ^ (-d : ℝ) * f x) x =
      -d * (nr x ^ (-d : ℝ) * f x) + nr x ^ (-d : ℝ) * car_D (.id ℝ (E d)) f x := by
    by_cases hx : x ∈ K
    · have h0 := hK0 hx
      rw [(((car_nr_X h0).comp (Real.hasDerivAt_rpow_const (Or.inl h0.ne'))).mul
        (hf.H _ x)).2, mul_assoc (-d : ℝ), ← Real.rpow_add_one h0.ne', sub_add_cancel]
      ring
    · rw [(h1.D _).zero hx, hf.zero hx, (hf.D _).zero hx]; simp
  simp_rw [h4] at h3
  rw [integral_add ((h1.int hK).const_mul _) (h2.int hK), integral_const_mul] at h3
  linarith

private theorem car_wint_W (hf : car_T K f) (hK : IsCompact K) (hK0 : K ⊆ {x | 0 < nr x})
    (i j : Fin d) : ∫ x, nr x ^ (-d : ℝ) * car_D (car_A i j) f x = 0 := by
  have h1 := hf.smul hK0 fun x hx => car_rpow_smooth (-d : ℝ) hx
  rw [← car_int_W h1 hK i j]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · have h0 := hK0 hx
    simp only
    rw [(((car_nr_W i j h0).comp (Real.hasDerivAt_rpow_const (Or.inl h0.ne'))).mul
      (hf.H _ x)).2]
    ring
  · simp only
    rw [(h1.D _).zero hx, (hf.D _).zero hx]; simp

end space

end

section

variable {d : ℕ}

section space

variable {K : Set (E d)} {f g : E d → ℝ}

private theorem car_T.sum {ι : Type*} (s : Finset ι) {F : ι → E d → ℝ} (h : ∀ i, car_T K (F i)) :
    car_T K fun x => ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using contDiff_const, by simp [tsupport]⟩
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih

/-- `h` is smooth, supported in `K`, and has integral zero for the weight `|x| ^ (-d)`. -/
private def car_N (K : Set (E d)) (h : E d → ℝ) : Prop :=
  car_T K h ∧ ∫ x, nr x ^ (-d : ℝ) * h x = 0

private theorem car_N.add (hK : IsCompact K) (hK0 : K ⊆ {x | 0 < nr x}) (hf : car_N K f)
    (hg : car_N K g) : car_N K fun x => f x + g x := by
  refine ⟨hf.1.add hg.1, ?_⟩
  simp_rw [mul_add]
  rw [integral_add ((hf.1.smul hK0 fun x hx => car_rpow_smooth _ hx).int hK)
    ((hg.1.smul hK0 fun x hx => car_rpow_smooth _ hx).int hK), hf.2, hg.2, add_zero]

private theorem car_N.sum (hK : IsCompact K) (hK0 : K ⊆ {x | 0 < nr x}) {ι : Type*} (s : Finset ι)
    {F : ι → E d → ℝ} (h : ∀ i, car_N K (F i)) : car_N K fun x => ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.sum ∅ fun i => (h i).1, by simp⟩
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add hK hK0 ih

/-- Products with a radial coefficient. -/
private theorem car_T.rad (hK0 : K ⊆ {x | 0 < nr x}) (hf : car_T K f) (hg : car_T K g) {c : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) : car_T K fun y => c (nr y) * (f y * g y) :=
  (hf.mul hg).smul hK0 fun x hx => hc.contDiffAt.comp x (car_nr_smooth hx)

private theorem car_rad_X (hf : car_T K f) (hg : car_T K g) {c : ℝ → ℝ} {c' : ℝ} {x : E d}
    (hx : 0 < nr x) (hc : HasDerivAt c c' (nr x)) :
    car_D (.id ℝ (E d)) (fun y => c (nr y) * (f y * g y)) x = c' * nr x * (f x * g x) +
      c (nr x) * (car_D (.id ℝ (E d)) f x * g x + f x * car_D (.id ℝ (E d)) g x) :=
  (((car_nr_X hx).comp hc).mul ((hf.H _ x).mul (hg.H _ x))).2

private theorem car_rad_W (hf : car_T K f) (hg : car_T K g) {c : ℝ → ℝ} {c' : ℝ} {x : E d}
    (hx : 0 < nr x) (hc : HasDerivAt c c' (nr x)) (i j : Fin d) :
    car_D (car_A i j) (fun y => c (nr y) * (f y * g y)) x =
      c (nr x) * (car_D (car_A i j) f x * g x + f x * car_D (car_A i j) g x) := by
  rw [(((car_nr_W i j hx).comp hc).mul ((hf.H _ x).mul (hg.H _ x))).2]
  ring

/-- The gradient in polar form. -/
private theorem car_grad (f : E d → ℝ) (x : E d) : nr x ^ 2 * ∑ i, pd i f x ^ 2 =
    car_D (.id ℝ (E d)) f x ^ 2 + (∑ i, ∑ j, car_D (car_A i j) f x ^ 2) / 2 := by
  have h1 (i j : Fin d) : car_D (car_A i j) f x ^ 2 = x i ^ 2 * pd j f x ^ 2 -
      2 * ((x i * pd i f x) * (x j * pd j f x)) + pd i f x ^ 2 * x j ^ 2 := by
    rw [car_D_W]; ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, car_D_X, car_nr_sq]
  ring

/-- The Laplacian in polar form. -/
private theorem car_lap (hf : car_T K f) (x : E d) : nr x ^ 2 * ∑ i, pd i (pd i f) x =
    car_D (.id ℝ (E d)) (car_D (.id ℝ (E d)) f) x + (d - 2) * car_D (.id ℝ (E d)) f x +
      (∑ i, ∑ j, car_D (car_A i j) (car_D (car_A i j) f) x) / 2 := by
  set B : Fin d → Fin d → ℝ := fun i j =>
    fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) with hB
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h2 (i : Fin d) : pd i (pd i f) x = B i i := by
    unfold pd
    rw [fderiv_clm_apply h1 (differentiableAt_const _)]
    simp [hB]
  have hs (i j : Fin d) : B i j = B j i :=
    ((hf.smooth.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq _ _
  have h3 : car_D (.id ℝ (E d)) (car_D (.id ℝ (E d)) f) x =
      ∑ i, ∑ j, x i * x j * B i j + ∑ i, x i * pd i f x := by
    have h (L : E d →L[ℝ] E d →L[ℝ] ℝ) (y : E d) :
        L y y = ∑ i, ∑ j, y i * y j * L (Pi.single i 1) (Pi.single j 1) := by
      conv_lhs => rw [show y = ∑ i, y i • (Pi.single i 1 : E d) by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_assoc, mul_left_comm]
    rw [car_D_D hf, ← car_D_X]
    exact congrArg (· + _) (h _ x)
  have h4 (i j : Fin d) : car_D (car_A i j) (car_D (car_A i j) f) x =
      x i ^ 2 * B j j - 2 * (x i * x j * B i j) + B i i * x j ^ 2 +
        2 * (if i = j then x i * pd i f x else 0) - x i * pd i f x * 1 - 1 * (x j * pd j f x) := by
    have h5 : fderiv ℝ f x (car_A i j (car_A i j x)) =
        car_A i j x i * pd j f x - car_A i j x j * pd i f x := by
      rw [car_A_apply]; simp [pd]
    rw [car_D_D hf, h5]
    have h6 := hs i j
    simp only [hB] at h6 ⊢
    simp only [car_A_apply, map_sub, map_smul, sub_apply,
      smul_apply, smul_eq_mul, Pi.sub_apply, Pi.smul_apply, h6]
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij, Ne.symm hij]; ring
  simp only [h2, h3, h4, car_D_X, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, car_nr_sq, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp
  ring

end space

end

section

variable {d : ℕ}

section space

variable {K : Set (E d)} {f v : E d → ℝ}

/-- The conjugated operator dominates the weighted norms up to a term with integral zero. -/
private theorem car_energy (hK : IsCompact K) (hK0 : K ⊆ {x | 0 < nr x}) (hf : car_T K f) {τ : ℝ}
    (hτ : 4 ≤ τ) (hK1 : ∀ x ∈ K, nr x < 1 / 2) : ∃ D : E d → ℝ, car_N K D ∧ ∀ x ∈ K,
    nr x * (τ ^ 3 / 16 * f x ^ 2 + 5 * τ * car_D (.id ℝ (E d)) f x ^ 2 +
      τ * (∑ i, ∑ j, car_D (car_A i j) f x ^ 2) / 2) ≤
    (car_D (.id ℝ (E d)) (car_D (.id ℝ (E d)) f) x +
      (2 * (τ * (1 - nr x)) + (d - 2)) * car_D (.id ℝ (E d)) f x +
      ((τ * (1 - nr x)) ^ 2 + (d - 2) * (τ * (1 - nr x)) - τ * nr x) * f x +
      (∑ i, ∑ j, car_D (car_A i j) (car_D (car_A i j) f) x) / 2) ^ 2 - D x := by
  let q : ℝ → ℝ := fun r => 2 * (τ * (1 - r)) + (d - 2)
  let c1 : ℝ → ℝ := fun r => -3 * τ * r
  let c2 : ℝ → ℝ := fun r => 3 / 2 * τ * r +
    ((τ * (1 - r)) ^ 2 + (d - 2) * (τ * (1 - r))) * (2 * (τ * (1 - r)) + (d - 2))
  let c3 : ℝ → ℝ := fun r => -(3 / 2) * τ * r
  let c4 : ℝ → ℝ := fun r => -(τ * (1 - r) + (d - 2) / 2)
  have sq : ContDiff ℝ ∞ q := by fun_prop
  have s1 : ContDiff ℝ ∞ c1 := by fun_prop
  have s2 : ContDiff ℝ ∞ c2 := by fun_prop
  have s3 : ContDiff ℝ ∞ c3 := by fun_prop
  have s4 : ContDiff ℝ ∞ c4 := by fun_prop
  have hg := hf.D (.id ℝ (E d))
  have hW (i j : Fin d) := hf.D (car_A i j)
  have NX {h : E d → ℝ} (hh : car_T K h) : car_N K (car_D (.id ℝ (E d)) h) :=
    ⟨hh.D _, car_wint_X hh hK hK0⟩
  have NW (i j : Fin d) {h : E d → ℝ} (hh : car_T K h) : car_N K (car_D (car_A i j) h) :=
    ⟨hh.D _, car_wint_W hh hK hK0 i j⟩
  refine ⟨_, ((((NX (hg.rad hK0 hg sq)).add hK hK0 (NX (hf.rad hK0 hg s1))).add hK hK0
    (NX (hf.rad hK0 hf s2))).add hK hK0 (car_N.sum hK hK0 Finset.univ fun i =>
      car_N.sum hK hK0 Finset.univ fun j => ((NW i j ((hW i j).rad hK0 hg sq)).add hK hK0
        (NW i j (hf.rad hK0 (hW i j) s3))).add hK hK0
          (NX ((hW i j).rad hK0 (hW i j) s4)))), fun x hx => ?_⟩
  have hr : 0 < nr x := hK0 hx
  have hr2 := hK1 x hx
  have e0 : HasDerivAt (fun r : ℝ => τ * (1 - r)) (-τ) (nr x) := by
    simpa using ((hasDerivAt_id (nr x)).const_sub 1).const_mul τ
  have eq : HasDerivAt q (2 * -τ) (nr x) := (e0.const_mul 2).add_const _
  have e1 : HasDerivAt c1 (-3 * τ) (nr x) :=
    ((hasDerivAt_id (nr x)).const_mul (-3 * τ)).congr_deriv (mul_one _)
  have e3 : HasDerivAt c3 (-(3 / 2) * τ) (nr x) :=
    ((hasDerivAt_id (nr x)).const_mul (-(3 / 2) * τ)).congr_deriv (mul_one _)
  have e4 : HasDerivAt c4 (- -τ) (nr x) := (e0.add_const _).neg
  have e2 : HasDerivAt c2 _ (nr x) := ((hasDerivAt_id (nr x)).const_mul (3 / 2 * τ)).add
    (((e0.pow 2).add (e0.const_mul ((d : ℝ) - 2))).mul eq)
  have hij (i j : Fin d) := car_D_comm hf (car_A i j) x
  simp only [car_rad_X hg hg hr eq, car_rad_X hf hg hr e1, car_rad_X hf hf hr e2,
    car_rad_W (hW _ _) hg hr eq, car_rad_W hf (hW _ _) hr e3,
    car_rad_X (hW _ _) (hW _ _) hr e4, hij]
  simp only [q, c1, c2, c3, c4, Pi.add_apply, Pi.pow_apply]
  have hS (a b c e : ℝ) : ∑ i, ∑ j,
      (a * (car_D (car_A i j) (car_D (car_A i j) f) x * car_D (.id ℝ (E d)) f x +
        car_D (car_A i j) f x * car_D (car_A i j) (car_D (.id ℝ (E d)) f) x) +
      b * (car_D (car_A i j) f x * car_D (car_A i j) f x +
        f x * car_D (car_A i j) (car_D (car_A i j) f) x) +
      (c * (car_D (car_A i j) f x * car_D (car_A i j) f x) +
        e * (car_D (car_A i j) (car_D (.id ℝ (E d)) f) x * car_D (car_A i j) f x +
          car_D (car_A i j) f x * car_D (car_A i j) (car_D (.id ℝ (E d)) f) x))) =
      (a * car_D (.id ℝ (E d)) f x + b * f x) *
        ∑ i, ∑ j, car_D (car_A i j) (car_D (car_A i j) f) x +
      (b + c) * ∑ i, ∑ j, car_D (car_A i j) f x ^ 2 +
      (a + 2 * e) * ∑ i, ∑ j, car_D (car_A i j) f x *
        car_D (car_A i j) (car_D (.id ℝ (E d)) f) x := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hS]
  generalize (∑ i, ∑ j, car_D (car_A i j) (car_D (car_A i j) f) x) = L
  generalize (∑ i, ∑ j, car_D (car_A i j) f x ^ 2) = H
  generalize (∑ i, ∑ j, car_D (car_A i j) f x * car_D (car_A i j) (car_D (.id ℝ (E d)) f) x) = M
  generalize car_D (.id ℝ (E d)) (car_D (.id ℝ (E d)) f) x = g2
  generalize car_D (.id ℝ (E d)) f x = g
  generalize f x = u
  generalize nr x = r at hr hr2 ⊢
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  generalize (d : ℝ) = δ at hd ⊢
  have hb : 0 ≤ τ * (2 * (τ * (1 - r)) + (δ - 2)) ^ 2 - 3 / 2 * τ -
      τ * ((τ * (1 - r)) ^ 2 + (δ - 2) * (τ * (1 - r))) - τ ^ 2 * r / 4 - τ ^ 3 / 16 := by
    have hq : τ / 2 ≤ 2 * (τ * (1 - r)) + (δ - 2) := by nlinarith
    have hq2 := pow_le_pow_left₀ (by linarith) hq 2
    have hr3 : τ * r ≤ τ / 2 := by nlinarith
    have : 0 ≤ (2 * (τ * (1 - r)) + (δ - 2)) ^ 2 - 3 / 2 -
        ((τ * (1 - r)) ^ 2 + (δ - 2) * (τ * (1 - r))) - τ * r / 4 - τ ^ 2 / 16 := by
      nlinarith [sq_nonneg (δ - 2)]
    linear_combination τ * this
  have h1 := mul_nonneg (mul_nonneg hr.le (sq_nonneg u)) hb
  have h2 := sq_nonneg (g2 + L / 2 + ((τ * (1 - r)) ^ 2 + (δ - 2) * (τ * (1 - r))) * u +
    τ * r * u / 2)
  have h3 := sq_nonneg ((2 * (τ * (1 - r)) + (δ - 2)) * g - τ * r * u)
  linear_combination h1 + h2 + h3

end space

end

section

variable {d : ℕ}

/-- The conjugating factor as a function of the radius. -/
private def car_a (τ r : ℝ) : ℝ := Real.exp (τ * r) * r ^ (-τ)

private theorem car_a_deriv (τ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (car_a τ) (-(τ * (1 - r)) * car_a τ r / r) r := by
  have h1 : HasDerivAt (fun r => Real.exp (τ * r)) (Real.exp (τ * r) * (τ * 1)) r :=
    ((hasDerivAt_id r).const_mul τ).exp
  refine (h1.mul (Real.hasDerivAt_rpow_const (Or.inl hr.ne'))).congr_deriv ?_
  rw [car_a, eq_div_iff hr.ne', Real.rpow_sub_one hr.ne']
  field_simp
  ring

private theorem car_a_sq (τ δ : ℝ) {r : ℝ} (hr : 0 < r) :
    Real.exp (2 * τ * r) * r ^ (-2 * τ - δ) = car_a τ r ^ 2 * r ^ (-δ) := by
  rw [car_a, show 2 * τ * r = τ * r + τ * r by ring, Real.exp_add,
    show -2 * τ - δ = -τ + -τ + -δ by ring, Real.rpow_add hr, Real.rpow_add hr]
  ring

section space

variable {K : Set (E d)} {v : E d → ℝ}

/-- First and second derivatives of the conjugated function. -/
private theorem car_conj (hK0 : K ⊆ {x | 0 < nr x}) (hv : car_T K v) (τ : ℝ) :
    car_T K (fun y => car_a τ (nr y) * v y) ∧ ∀ x ∈ K,
      car_D (.id ℝ (E d)) (fun y => car_a τ (nr y) * v y) x =
        car_a τ (nr x) * (car_D (.id ℝ (E d)) v x - τ * (1 - nr x) * v x) ∧
      car_D (.id ℝ (E d)) (car_D (.id ℝ (E d)) (fun y => car_a τ (nr y) * v y)) x = car_a τ (nr x) *
        (car_D (.id ℝ (E d)) (car_D (.id ℝ (E d)) v) x -
          2 * (τ * (1 - nr x)) * car_D (.id ℝ (E d)) v x +
          ((τ * (1 - nr x)) ^ 2 + τ * nr x) * v x) ∧ ∀ i j,
      car_D (car_A i j) (fun y => car_a τ (nr y) * v y) x =
        car_a τ (nr x) * car_D (car_A i j) v x ∧
      car_D (car_A i j) (car_D (car_A i j) (fun y => car_a τ (nr y) * v y)) x =
        car_a τ (nr x) * car_D (car_A i j) (car_D (car_A i j) v) x := by
  have ha {x : E d} (hx : 0 < nr x) : ContDiffAt ℝ ∞ (fun y : E d => car_a τ (nr y)) x :=
    (contDiffAt_const.mul (car_nr_smooth hx)).exp.mul (car_rpow_smooth _ hx)
  have hT := hv.smul hK0 fun x hx => ha hx
  have aX {x : E d} (hx : 0 < nr x) : car_H (.id ℝ (E d)) (fun y : E d => car_a τ (nr y))
      (-(τ * (1 - nr x)) * car_a τ (nr x)) x := by
    have h := (car_nr_X hx).comp (car_a_deriv τ hx)
    rwa [div_mul_cancel₀ _ hx.ne'] at h
  have aW (i j) {x : E d} (hx : 0 < nr x) :
      car_H (car_A i j) (fun y : E d => car_a τ (nr y)) 0 x := by
    simpa using (car_nr_W i j hx).comp (car_a_deriv τ hx)
  have hX : car_D (.id ℝ (E d)) (fun y => car_a τ (nr y) * v y) =
      fun y => car_a τ (nr y) * (car_D (.id ℝ (E d)) v y + -(τ * (1 - nr y)) * v y) := by
    funext x
    by_cases hx : x ∈ K
    · rw [((aX (hK0 hx)).mul (hv.H _ x)).2]; ring
    · rw [(hT.D _).zero hx, (hv.D _).zero hx, hv.zero hx]; simp
  have hW (i j) : car_D (car_A i j) (fun y => car_a τ (nr y) * v y) =
      fun y => car_a τ (nr y) * car_D (car_A i j) v y := by
    funext x
    by_cases hx : x ∈ K
    · rw [((aW i j (hK0 hx)).mul (hv.H _ x)).2]; ring
    · rw [(hT.D _).zero hx, (hv.D _).zero hx]; simp
  refine ⟨hT, fun x hx => ⟨?_, ?_, fun i j => ⟨by rw [hW], ?_⟩⟩⟩
  · rw [hX]; ring
  · have hc : HasDerivAt (fun r : ℝ => -(τ * (1 - r))) τ (nr x) :=
      (((hasDerivAt_id (nr x)).const_sub 1).const_mul τ).neg.congr_deriv (by simp)
    rw [hX, ((aX (hK0 hx)).mul (((hv.D _).H _ x).add
      (((car_nr_X (hK0 hx)).comp hc).mul (hv.H _ x)))).2]
    ring
  · rw [hW, ((aW i j (hK0 hx)).mul ((hv.D _).H _ x)).2]; ring

end space

/-- Carleman inequality with a singular radial weight. -/
private theorem carleman (d : ℕ) : ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ ∀ τ, τ₀ ≤ τ → ∀ v : E d → ℝ,
    ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ {x | 0 < nr x ∧ nr x < 1 / 2} →
    ∫ x, Real.exp (2 * τ * nr x) * nr x ^ (-2 * τ - d) *
        (nr x * (τ ^ 3 * v x ^ 2 + τ * (nr x ^ 2 * ∑ i, pd i v x ^ 2))) ≤
      C * ∫ x, Real.exp (2 * τ * nr x) * nr x ^ (-2 * τ - d) *
        (nr x ^ 2 * ∑ i, pd i (pd i v) x) ^ 2 := by
  refine ⟨48, 4, by norm_num, by norm_num, fun τ hτ v hv hc hs => ?_⟩
  set K := tsupport v
  have hK : IsCompact K := hc
  have hK0 : K ⊆ {x | 0 < nr x} := fun x hx => (hs hx).1
  have hT : car_T K v := ⟨hv, Subset.rfl⟩
  obtain ⟨hf, hD⟩ := car_conj hK0 hT τ
  obtain ⟨D, ⟨hDT, hD0⟩, hDE⟩ := car_energy hK hK0 hf hτ fun x hx => (hs hx).2
  have hL : car_T K fun x => ∑ i, pd i (pd i v) x := .sum _ fun i => (hT.pd i).pd i
  have hR : Integrable fun x => Real.exp (2 * τ * nr x) * nr x ^ (-2 * τ - d) *
      (nr x ^ 2 * ∑ i, pd i (pd i v) x) ^ 2 := by
    have := ((hL.mul hL).smul hK0 (a := fun x => Real.exp (2 * τ * nr x) *
      nr x ^ (-2 * τ - d) * nr x ^ 4) fun x hx =>
        ((contDiffAt_const.mul (car_nr_smooth hx)).exp.mul (car_rpow_smooth _ hx)).mul
          ((car_nr_smooth hx).pow 4)).int hK
    refine this.congr (Eventually.of_forall fun x => ?_)
    ring
  have hDi := (hDT.smul hK0 fun x hx => car_rpow_smooth (-d : ℝ) hx).int hK
  have h0 (x : E d) : 0 ≤ nr x := Real.sqrt_nonneg _
  have hτ0 : 0 ≤ τ := by linarith
  calc _ ≤ ∫ x, 48 * (Real.exp (2 * τ * nr x) * nr x ^ (-2 * τ - d) *
        (nr x ^ 2 * ∑ i, pd i (pd i v) x) ^ 2 - nr x ^ (-d : ℝ) * D x) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_)
          ((hR.sub hDi).const_mul 48) (Eventually.of_forall fun x => ?_)
        · have := h0 x
          have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (pd i v x)
          simp only [Pi.zero_apply]
          positivity
        · by_cases hx : x ∈ K
          · have hr : 0 < nr x := hK0 hx
            have hE := hDE x hx
            obtain ⟨e1, e2, e3⟩ := hD x hx
            simp only [e1, e2, (e3 _ _).1, (e3 _ _).2, mul_pow, ← Finset.mul_sum] at hE
            simp only [car_grad, car_lap hT, car_a_sq _ _ hr]
            have hH : 0 ≤ ∑ i, ∑ j, car_D (car_A i j) v x ^ 2 :=
              Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
            have hw : 0 ≤ nr x ^ (-d : ℝ) := Real.rpow_nonneg (h0 x) _
            have hr2 := (hs hx).2
            generalize (∑ i, ∑ j, car_D (car_A i j) (car_D (car_A i j) v) x) = L at *
            generalize (∑ i, ∑ j, car_D (car_A i j) v x ^ 2) = H at *
            generalize car_D (.id ℝ (E d)) (car_D (.id ℝ (E d)) v) x = v2 at *
            generalize car_D (.id ℝ (E d)) v x = v1 at *
            generalize nr x ^ (-d : ℝ) = w at *
            generalize car_a τ (nr x) = a at *
            generalize v x = u at *
            generalize nr x = r at *
            have hb : (τ * (1 - r)) ^ 2 ≤ τ ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg hτ0 (by linarith)) (by nlinarith) 2
            have h1 : τ ^ 3 * u ^ 2 + τ * (v1 ^ 2 + H / 2) ≤ 48 * (τ ^ 3 / 16 * u ^ 2 +
                5 * τ * (v1 - τ * (1 - r) * u) ^ 2 + τ * H / 2) := by
              have h2 := mul_nonneg hτ0 (sq_nonneg (v1 - 2 * (τ * (1 - r) * u)))
              have h3 := mul_nonneg hτ0 (sq_nonneg (v1 - τ * (1 - r) * u))
              have h4 := mul_nonneg hτ0 (mul_nonneg (sub_nonneg.2 hb) (sq_nonneg u))
              have h5 := mul_nonneg hτ0 hH
              linear_combination h2 + 238 * h3 + 2 * h4 + 47 / 2 * h5
            have h6 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (sq_nonneg a) hw) hr.le)
            have h7 := mul_le_mul_of_nonneg_left hE hw
            linear_combination h6 + 48 * h7
          · simp [hT.zero hx, (hT.pd _).zero hx, ((hT.pd _).pd _).zero hx, hDT.zero hx]
    _ = _ := by rw [integral_const_mul, integral_sub hR hDi, hD0, sub_zero]

end

section

/-! Unique continuation, part 2: the Carleman estimate for cut off solutions. -/

variable {d : ℕ}

/-- A function vanishing on an open set has vanishing derivatives there. -/
private theorem uco_pd_van {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : E d → F}
    {S : Set (E d)} (hS : IsOpen S) (h : ∀ y ∈ S, V y = 0) (i : Fin d) :
    ∀ y ∈ S, pd i V y = 0 := fun y hy => by
  have h1 : V =ᶠ[𝓝 y] fun _ => 0 := by filter_upwards [hS.mem_nhds hy] with z hz using h z hz
  rw [(uco_pd_congr h1 i).self_of_nhds, uco_pd_const]; rfl

/-- The Carleman inequality for complex valued functions supported in an annulus. -/
private theorem uco_carl (d : ℕ) : ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ ∀ τ, τ₀ ≤ τ → ∀ V : E d → ℂ,
    ContDiff ℝ ∞ V → ∀ s ρ : ℝ, 0 < s → ρ < 1 / 2 → (∀ y, nr y < s → V y = 0) →
    (∀ y, ρ < nr y → V y = 0) →
    ∫ y, uco_w d τ (nr y) *
        (nr y * (τ ^ 3 * ‖V y‖ ^ 2 + τ * (nr y ^ 2 * ∑ i, ‖pd i V y‖ ^ 2))) ≤
      C * ∫ y, uco_w d τ (nr y) * (nr y ^ 2 * ‖∑ i, pd i (pd i V) y‖) ^ 2 := by
  obtain ⟨C, τ₀, hC, hτ₀, H⟩ := carleman d
  refine ⟨C, τ₀, hC, hτ₀, fun τ hτ V hV s ρ hs hρ h1 h2 => ?_⟩
  have o1 : IsOpen {y : E d | nr y < s} := isOpen_lt uco_nr_cont continuous_const
  have o2 : IsOpen {y : E d | ρ < nr y} := isOpen_lt continuous_const uco_nr_cont
  have p1 := fun i => uco_pd_van o1 h1 i
  have p2 := fun i => uco_pd_van o2 h2 i
  have q1 := fun i => uco_pd_van o1 (p1 i) i
  have q2 := fun i => uco_pd_van o2 (p2 i) i
  have c0 := uco_nr_cont (d := d)
  have c1 := hV.continuous
  have c2 := fun i => (fla_pd_smooth hV i).continuous
  have c3 := fun i => (fla_pd_smooth (fla_pd_smooth hV i) i).continuous
  have key : ∀ L : ℂ →L[ℝ] ℝ,
      Integrable (fun y => uco_w d τ (nr y) * (nr y * (τ ^ 3 * L (V y) ^ 2 +
        τ * (nr y ^ 2 * ∑ i, L (pd i V y) ^ 2)))) ∧
      Integrable (fun y => uco_w d τ (nr y) * (nr y ^ 2 * L (∑ i, pd i (pd i V) y)) ^ 2) ∧
      ∫ y, uco_w d τ (nr y) * (nr y * (τ ^ 3 * L (V y) ^ 2 +
        τ * (nr y ^ 2 * ∑ i, L (pd i V y) ^ 2))) ≤
      C * ∫ y, uco_w d τ (nr y) * (nr y ^ 2 * L (∑ i, pd i (pd i V) y)) ^ 2 := by
    intro L
    refine ⟨uco_w_int τ (by fun_prop) (ρ := ρ) hs (fun y hy => ?_) (fun y hy => ?_),
      uco_w_int τ (by fun_prop) (ρ := ρ) hs (fun y hy => ?_) (fun y hy => ?_), ?_⟩
    · simp [h1 y hy, fun i => p1 i y hy]
    · simp [h2 y hy, fun i => p2 i y hy]
    · simp [fun i => q1 i y hy]
    · simp [fun i => q2 i y hy]
    · have := H τ hτ (fun y => L (V y)) (L.contDiff.comp hV)
        (uco_supp (ρ := ρ) fun y hy => by rw [h2 y hy, map_zero]) ?_
      · simp only [uco_pd_clm L hV, uco_pd_clm L (fla_pd_smooth hV _), ← map_sum] at this
        exact this
      · refine (closure_minimal (t := {y | s ≤ nr y ∧ nr y ≤ ρ}) (fun y hy => ?_)
          ((isClosed_le continuous_const c0).inter (isClosed_le c0 continuous_const))).trans
          fun y hy => ⟨hs.trans_le hy.1, hy.2.trans_lt hρ⟩
        by_contra hn
        refine hy ?_
        rcases not_and_or.1 hn with h | h
        · simp [h1 y (not_le.1 h)]
        · simp [h2 y (not_le.1 h)]
  obtain ⟨a1, a2, a3⟩ := key Complex.reCLM
  obtain ⟨b1, b2, b3⟩ := key Complex.imCLM
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = Complex.reCLM z ^ 2 + Complex.imCLM z ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have e1 := integral_add a1 b1
  have e2 := integral_add a2 b2
  calc _ = _ := integral_congr_ae (ae_of_all _ fun y => ?_)
    _ ≤ _ := e1.trans_le (add_le_add a3 b3)
    _ = _ := (mul_add C _ _).symm.trans (congrArg (C * ·) (e2.symm.trans
      (integral_congr_ae (ae_of_all _ fun y => ?_))))
  · simp only [hn, Finset.sum_add_distrib]; ring
  · simp only [mul_pow, hn]; ring

/-- Pointwise bound of the Laplacian of a cut off solution. -/
private theorem uco_pt {η : E d → ℝ} {U : E d → ℂ} (hη : ContDiff ℝ ∞ η) (hU : ContDiff ℝ ∞ U)
    {c : E d → E d} {ν : ℂ} {M δ g : ℝ} {y : E d} (hM : ∀ i, |c y i| ≤ M)
    (hδ : ‖Res c ν U y‖ ≤ δ) (h1 : nr y ≤ 1) (hη1 : |η y| ≤ 1)
    (g1 : ∀ i, nr y * |pd i η y| ≤ g) (g2 : ∀ i, nr y ^ 2 * |pd i (pd i η) y| ≤ g) :
    (nr y ^ 2 * ‖∑ i, pd i (pd i (fun y => η y • U y)) y‖) ^ 2 ≤
      5 * (4 + 4 * ‖ν‖ ^ 2 + 4 * M ^ 2 * d + (2 * |M| * d + d) ^ 2 + 4 * d) *
        (nr y * (‖η y • U y‖ ^ 2 + nr y ^ 2 * ∑ i, ‖pd i (fun y => η y • U y) y‖ ^ 2) + δ ^ 2 +
          g ^ 2 * (‖U y‖ ^ 2 + nr y ^ 2 * ∑ i, ‖pd i U y‖ ^ 2)) := by
  have hr := uco_nr_nonneg y
  have hδ0 := (norm_nonneg _).trans hδ
  have hM' : ∀ i, |c y i| ≤ |M| := fun i => (hM i).trans (le_abs_self M)
  have eR : ∑ i, pd i (pd i U) y = (2 : ℝ) • (Res c ν U y + ν * U y - ∑ i, c y i • pd i U y) := by
    simp only [Res, Finset.sum_add_distrib, Complex.real_smul, ← Finset.sum_div]
    push_cast; ring
  have eV : ∑ i, pd i (pd i (fun y => η y • U y)) y =
      (2 * η y) • Res c ν U y + (2 : ℝ) • (ν * (η y • U y)) -
        (2 : ℝ) • ∑ i, c y i • pd i (fun y => η y • U y) y +
        (∑ i, (2 * (c y i * pd i η y) + pd i (pd i η) y)) • U y +
        (2 : ℝ) • ∑ i, pd i η y • pd i U y := by
    have e1 : ∑ i, c y i • pd i (fun y => η y • U y) y =
        η y • ∑ i, c y i • pd i U y + (∑ i, c y i * pd i η y) • U y := by
      simp only [uco_pd_smul hη hU, smul_add, Finset.sum_add_distrib, Finset.smul_sum,
        Finset.sum_smul, smul_smul, mul_comm (c y _) (η y)]
    simp only [e1, uco_pd2_smul hη hU, Finset.sum_add_distrib, ← Finset.smul_sum,
      ← Finset.sum_smul, eR, ← Finset.mul_sum, mul_smul_comm]
    module
  set V : E d → ℂ := fun y => η y • U y
  set r := nr y
  have hs1 : ∀ W : E d → ℂ, (∑ i, ‖pd i W y‖) ^ 2 ≤ d * ∑ i, ‖pd i W y‖ ^ 2 := fun W => by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖pd i W y‖)
  have b3 : ‖∑ i, c y i • pd i V y‖ ≤ |M| * ∑ i, ‖pd i V y‖ := by
    rw [Finset.mul_sum]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM' i) (norm_nonneg _)
  have b5 : r * ‖∑ i, pd i η y • pd i U y‖ ≤ g * ∑ i, ‖pd i U y‖ := by
    rw [Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hr).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (g1 i) (norm_nonneg _)
  have b4 : r ^ 2 * |∑ i, (2 * (c y i * pd i η y) + pd i (pd i η) y)| ≤ (2 * |M| * d + d) * g := by
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg r)).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (g := fun _ => 2 * |M| * g + g) fun i _ => ?_).trans_eq
      (by simp; ring)
    calc _ ≤ r ^ 2 * (2 * (|c y i| * |pd i η y|) + |pd i (pd i η) y|) := by
          gcongr; refine (abs_add_le _ _).trans (le_of_eq ?_); simp [abs_mul]
      _ = 2 * (|c y i| * (r * (r * |pd i η y|))) + r ^ 2 * |pd i (pd i η) y| := by ring
      _ ≤ 2 * (|M| * (1 * g)) + g := by
          have := g1 i
          have := g2 i
          have := hM' i
          gcongr
      _ = _ := by ring
  have hV0 := norm_nonneg (V y)
  have hU0 := norm_nonneg (U y)
  have hSV : 0 ≤ ∑ i, ‖pd i V y‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hSU : 0 ≤ ∑ i, ‖pd i U y‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have r2 : r ^ 2 ≤ 1 := pow_le_one₀ hr h1
  have key : r ^ 2 * ‖∑ i, pd i (pd i V) y‖ ≤ 2 * δ + 2 * ‖ν‖ * (r ^ 2 * ‖V y‖) +
      2 * |M| * (r ^ 2 * ∑ i, ‖pd i V y‖) + (2 * |M| * d + d) * (g * ‖U y‖) +
      2 * (g * (r * ∑ i, ‖pd i U y‖)) := by
    have t : ‖∑ i, pd i (pd i V) y‖ ≤ 2 * δ + 2 * (‖ν‖ * ‖V y‖) +
        2 * ‖∑ i, c y i • pd i V y‖ +
        |∑ i, (2 * (c y i * pd i η y) + pd i (pd i η) y)| * ‖U y‖ +
        2 * ‖∑ i, pd i η y • pd i U y‖ := by
      rw [eV]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_))
        ?_)) ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
        calc _ ≤ 2 * 1 * δ := by gcongr
          _ = _ := by ring
      · rw [norm_smul, norm_mul, Real.norm_two]
      · rw [norm_smul, Real.norm_two]
      · rw [norm_smul, Real.norm_eq_abs]
      · rw [norm_smul, Real.norm_two]
    refine (mul_le_mul_of_nonneg_left t (sq_nonneg r)).trans ?_
    have k1 := mul_le_mul_of_nonneg_right r2 hδ0
    have k3 := mul_le_mul_of_nonneg_left b3 (sq_nonneg r)
    have k4 := mul_le_mul_of_nonneg_right b4 hU0
    have k5 := mul_le_mul_of_nonneg_left b5 hr
    linarith
  have hQV : 0 ≤ ∑ i, ‖pd i V y‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hQU : 0 ≤ ∑ i, ‖pd i U y‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSV2 := hs1 V
  have hSU2 := hs1 U
  have hM2 : |M| ^ 2 = M ^ 2 := sq_abs M
  generalize (∑ i, ‖pd i V y‖) = SV at *
  generalize (∑ i, ‖pd i U y‖) = SU at *
  generalize (∑ i, ‖pd i V y‖ ^ 2) = QV at *
  generalize (∑ i, ‖pd i U y‖ ^ 2) = QU at *
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have r4 : r ^ 4 ≤ r := pow_le_of_le_one hr h1 (by norm_num)
  have r43 : r ^ 4 ≤ r ^ 3 := pow_le_pow_of_le_one hr h1 (by norm_num)
  have five : ∀ a b c d e : ℝ, (a + b + c + d + e) ^ 2 ≤
      5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := fun a b c d e => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
      sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (c - d),
      sq_nonneg (c - e), sq_nonneg (d - e)]
  refine ((pow_le_pow_left₀ (by positivity) key 2).trans (five _ _ _ _ _)).trans ?_
  have m2 : (2 * ‖ν‖ * (r ^ 2 * ‖V y‖)) ^ 2 ≤ 4 * ‖ν‖ ^ 2 * (r * ‖V y‖ ^ 2) := by
    calc _ = 4 * ‖ν‖ ^ 2 * (r ^ 4 * ‖V y‖ ^ 2) := by ring
      _ ≤ _ := by gcongr
  have m3 : (2 * |M| * (r ^ 2 * SV)) ^ 2 ≤ 4 * M ^ 2 * d * (r * (r ^ 2 * QV)) := by
    calc _ = 4 * M ^ 2 * (r ^ 4 * SV ^ 2) := by rw [← hM2]; ring
      _ ≤ 4 * M ^ 2 * (r ^ 3 * (d * QV)) := by gcongr
      _ = _ := by ring
  have m5 : (2 * (g * (r * SU))) ^ 2 ≤ 4 * d * (g ^ 2 * (r ^ 2 * QU)) := by
    calc _ = 4 * (g ^ 2 * (r ^ 2 * SU ^ 2)) := by ring
      _ ≤ 4 * (g ^ 2 * (r ^ 2 * (d * QU))) := by gcongr
      _ = _ := by ring
  have m4 : ((2 * |M| * d + d) * (g * ‖U y‖)) ^ 2 =
    (2 * |M| * d + d) ^ 2 * (g ^ 2 * ‖U y‖ ^ 2) := by ring
  rw [m4]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left (add_le_add (add_le_add
    (le_refl ((2 * δ) ^ 2)) m2) m3) _) m5) (by norm_num)).trans ?_
  have hA : 0 ≤ (2 * |M| * d + d) ^ 2 := sq_nonneg _
  have n1 : 0 ≤ r * ‖V y‖ ^ 2 := by positivity
  have n2 : 0 ≤ r * (r ^ 2 * QV) := by positivity
  have n3 : 0 ≤ g ^ 2 * ‖U y‖ ^ 2 := by positivity
  have n4 : 0 ≤ g ^ 2 * (r ^ 2 * QU) := by positivity
  have n5 : 0 ≤ δ ^ 2 := sq_nonneg _
  have n6 : 0 ≤ ‖ν‖ ^ 2 := sq_nonneg _
  have n7 : 0 ≤ M ^ 2 * d := by positivity
  generalize (2 * |M| * d + d) ^ 2 = A at *
  generalize ‖ν‖ ^ 2 = N at *
  have e : r * (‖V y‖ ^ 2 + r ^ 2 * QV) + δ ^ 2 + g ^ 2 * (‖U y‖ ^ 2 + r ^ 2 * QU) =
    r * ‖V y‖ ^ 2 + r * (r ^ 2 * QV) + δ ^ 2 + g ^ 2 * ‖U y‖ ^ 2 + g ^ 2 * (r ^ 2 * QU) := by ring
  rw [e, mul_pow, mul_assoc 5]
  generalize r * ‖V y‖ ^ 2 = x1 at *
  generalize r * (r ^ 2 * QV) = x2 at *
  generalize g ^ 2 * ‖U y‖ ^ 2 = x3 at *
  generalize g ^ 2 * (r ^ 2 * QU) = x4 at *
  generalize δ ^ 2 = x5 at *
  have hK : 0 ≤ 4 * M ^ 2 * d := by linarith
  generalize 4 * M ^ 2 * (d : ℝ) = K at *
  gcongr 5 * ?_
  have : 0 ≤ (4 + 4 * N + K + A + 4 * d) * (x1 + x2 + x5 + x3 + x4) -
      (4 * x5 + 4 * N * x1 + K * x2 + A * x3 + 4 * d * x4) := by
    ring_nf; positivity
  linarith

end

section

/-! Unique continuation, part 3: the three spheres type inequality. -/

variable {d : ℕ}

private theorem uco_meas (ρ : ℝ) : MeasurableSet {y : E d | nr y < ρ} :=
  (isOpen_lt uco_nr_cont continuous_const).measurableSet

private theorem uco_sub (ρ : ℝ) : {y : E d | nr y < ρ} ⊆ Metric.closedBall 0 ρ := fun y hy => by
  rw [mem_closedBall_zero_iff]; exact (uco_norm_le y).trans (le_of_lt hy)

private theorem uco_intOn {f : E d → ℝ} (hf : Continuous f) (ρ : ℝ) :
    IntegrableOn f {y | nr y < ρ} :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set (uco_sub ρ)

private theorem uco_chi_nonneg (ρ : ℝ) (y : E d) : 0 ≤ uco_chi ρ y := (uco_K_mem _).1

private theorem uco_chi_int {ρ : ℝ} (hρ : 0 < ρ) {f : E d → ℝ} (hf : Continuous f) :
    Integrable fun y => uco_chi ρ y * f y :=
  ((uco_chi_smooth ρ).continuous.mul hf).integrable_of_hasCompactSupport
    (uco_chi_supp hρ).mul_right

private theorem uco_bump {ρ : ℝ} (hρ : 0 < ρ) {f : E d → ℝ} (hf : Continuous f)
    (h0 : ∀ y, 0 ≤ f y) :
    ∫ y, uco_chi ρ y * f y ≤ ∫ y in {y | nr y < 2 * ρ}, f y := by
  rw [← integral_indicator (uco_meas _)]
  refine integral_mono (uco_chi_int hρ hf) ((uco_intOn hf _).integrable_indicator (uco_meas _))
    fun y => ?_
  by_cases hy : nr y < 2 * ρ
  · rw [indicator_of_mem (show y ∈ {y : E d | nr y < 2 * ρ} from hy)]
    exact mul_le_of_le_one_left (h0 y) (uco_K_mem _).2
  · rw [indicator_of_notMem (show y ∉ {y : E d | nr y < 2 * ρ} from hy)]
    simp only []
    rw [uco_chi_zero hρ (by linarith [not_lt.1 hy]), zero_mul]

private theorem uco_chi_vol {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) :
    ∫ y : E d, uco_chi ρ y ≤ volume.real {y : E d | nr y < 2} := by
  have h := uco_bump (d := d) hρ (continuous_const (y := (1 : ℝ))) fun _ => zero_le_one
  simp only [mul_one, integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at h
  refine h.trans (measureReal_mono (fun y (hy : nr y < 2 * ρ) => ?_)
    ((measure_mono (uco_sub 2)).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne)
  exact hy.trans_le (by linarith)

/-- The scaled Caccioppoli inequality. -/
private theorem uco_cacc (d : ℕ) (M : ℝ) (ν : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
    ∀ (U : E d → ℂ) (c : E d → E d) (δ : ℝ), ContDiff ℝ ∞ U →
    (∀ y, nr y < 2 * ρ → ∀ i, |c y i| ≤ M) → (∀ y, nr y < 2 * ρ → ‖Res c ν U y‖ ≤ δ) →
    ρ ^ 2 * ∫ y, uco_chi ρ y * ∑ i, ‖pd i U y‖ ^ 2 ≤
      C * ((∫ y in {y | nr y < 2 * ρ}, ‖U y‖ ^ 2) + δ ^ 2) := by
  obtain ⟨G, hG, H⟩ := uco_chi_bound d
  set κ : ℝ := 4 * ‖ν‖ + 4 * d * M ^ 2 + 2
  have hκ : 0 ≤ κ := by positivity
  set v := volume.real {y : E d | nr y < 2}
  have hv : 0 ≤ v := measureReal_nonneg
  refine ⟨d * G + κ + 2 * v, by positivity, fun ρ hρ h1 U c δ hU hM hδ => ?_⟩
  have hz : ∀ y : E d, uco_chi ρ y ≠ 0 → nr y < 2 * ρ := fun y hy => by
    by_contra h
    exact hy (uco_chi_zero hρ (by linarith [not_lt.1 h]))
  have hc := fla_cacc hU (uco_chi_smooth ρ) (uco_chi_supp hρ) (uco_chi_nonneg ρ)
    (fun x hx => hM x (hz x hx)) (fun x hx => hδ x (hz x hx))
  have cU : Continuous fun y => ‖U y‖ ^ 2 := by have := hU.continuous; fun_prop
  have c3 := fun i => (fla_pd_smooth (fla_pd_smooth (uco_chi_smooth (d := d) ρ) i) i).continuous
  have hp : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le h1
  have hvan : ∀ i, ∀ y ∈ {y : E d | 3 / 2 * ρ < nr y}, pd i (pd i (uco_chi ρ)) y = 0 := fun i =>
    have o := isOpen_lt continuous_const uco_nr_cont
    uco_pd_van o (uco_pd_van o (fun y hy => uco_chi_zero hρ (le_of_lt hy)) i) i
  have hle : ρ ^ 2 * ∫ x, ((∑ i, pd i (pd i (uco_chi ρ)) x) + κ * uco_chi ρ x) * ‖U x‖ ^ 2 ≤
      (d * G + κ) * ∫ y in {y | nr y < 2 * ρ}, ‖U y‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_indicator (uco_meas _)]
    refine integral_mono (Integrable.const_mul (Continuous.integrable_of_hasCompactSupport ?_ ?_) _)
      ((uco_intOn (cU.const_mul _) _).integrable_indicator (uco_meas _)) fun y => ?_
    · have := (uco_chi_smooth (d := d) ρ).continuous
      fun_prop
    · refine uco_supp (ρ := 3 / 2 * ρ) fun y hy => ?_
      simp [hvan _ y hy, uco_chi_zero hρ hy.le]
    · by_cases hy : nr y < 2 * ρ
      · rw [indicator_of_mem (show y ∈ {y : E d | nr y < 2 * ρ} from hy)]
        simp only []
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [mul_add, Finset.mul_sum]
        refine add_le_add ((Finset.sum_le_sum (g := fun _ => G) fun i _ => ?_).trans_eq
          (by simp)) ?_
        · refine le_trans ?_ (H ρ hρ y i).1
          gcongr; exact le_abs_self _
        · have := uco_K_mem (ρ⁻¹ • y)
          have h2 : ρ ^ 2 * uco_chi ρ y ≤ 1 := (mul_le_of_le_one_left this.1 hp).trans this.2
          nlinarith
      · rw [indicator_of_notMem (show y ∉ {y : E d | nr y < 2 * ρ} from hy)]
        have h3 : 3 / 2 * ρ < nr y := by linarith [not_lt.1 hy]
        simp [hvan _ y h3, uco_chi_zero hρ h3.le]
  have h4 := uco_chi_vol (d := d) hρ h1
  have h5 : 0 ≤ ∫ y : E d, uco_chi ρ y := integral_nonneg (uco_chi_nonneg ρ)
  have h6 : 0 ≤ ∫ y in {y | nr y < 2 * ρ}, ‖U y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h7 : ρ ^ 2 * (2 * δ ^ 2 * ∫ y : E d, uco_chi ρ y) ≤ 1 * (2 * δ ^ 2 * v) := by gcongr
  have h8 := mul_le_mul_of_nonneg_left hc (sq_nonneg ρ)
  have h9 : 0 ≤ (d * G + κ) * δ ^ 2 := by positivity
  have h10 := mul_nonneg hv h6
  linarith

/-- A cut off function vanishes with its derivatives off the annulus. -/
private theorem uco_cut {s R : ℝ} (hs : 0 < s) (hR : 0 < R) (U : E d → ℂ) (y : E d)
    (hy : nr y < s ∨ 3 / 2 * R < nr y) : uco_eta s R y • U y = 0 ∧
    (∀ i, pd i (fun y => uco_eta s R y • U y) y = 0) ∧
    ∀ i, pd i (pd i fun y => uco_eta s R y • U y) y = 0 := by
  have o : IsOpen {y : E d | nr y < s ∨ 3 / 2 * R < nr y} :=
    (isOpen_lt uco_nr_cont continuous_const).union (isOpen_lt continuous_const uco_nr_cont)
  have h : ∀ y ∈ {y : E d | nr y < s ∨ 3 / 2 * R < nr y}, uco_eta s R y • U y = 0 := by
    rintro y (h | h)
    · rw [uco_eta, uco_chi_one hs h.le]; simp
    · rw [uco_eta, uco_chi_zero hR h.le]; simp
  exact ⟨h y hy, fun i => uco_pd_van o h i y hy, fun i => uco_pd_van o (uco_pd_van o h i) i y hy⟩

/-- The error terms of the Carleman estimate. -/
private def uco_F (d : ℕ) (C₀ G τ s R δ : ℝ) (U : E d → ℂ) (y : E d) : ℝ :=
  C₀ * (uco_w d τ s * δ ^ 2 * uco_chi (2 * R) y +
    G ^ 2 * (uco_w d τ R * (uco_chi (2 * R) y * ‖U y‖ ^ 2 +
      uco_chi (2 * R) y * ∑ i, ‖pd i U y‖ ^ 2) + uco_w d τ s * (uco_chi (2 * s) y * ‖U y‖ ^ 2 +
      (2 * s) ^ 2 * (uco_chi (2 * s) y * ∑ i, ‖pd i U y‖ ^ 2))))

/-- Pointwise bound of the weighted Laplacian of a cut off approximate solution. -/
private theorem uco_F_pt (hd : 0 < d) {M τ s R C₀ G δ : ℝ} {ν : ℂ} (hR : 0 < R) (hR1 : R ≤ 1 / 8)
    (tpos : 0 ≤ τ) (hs : 0 < s) (hsR : 4 * s ≤ R) {U : E d → ℂ} {c : E d → E d}
    (hU : ContDiff ℝ ∞ U) (hM : ∀ y, nr y < 4 * R → ∀ i, |c y i| ≤ M)
    (hδ : ∀ y, nr y < 4 * R → ‖Res c ν U y‖ ≤ δ)
    (He : ∀ s R : ℝ, 0 < s → 0 < R → ∀ (x : E d) (i : Fin d),
      nr x * |pd i (uco_eta s R) x| ≤ G ∧ nr x ^ 2 * |pd i (pd i (uco_eta s R)) x| ≤ G)
    (hC₀ : C₀ = 5 * (4 + 4 * ‖ν‖ ^ 2 + 4 * M ^ 2 * d + (2 * |M| * d + d) ^ 2 + 4 * d)) (y : E d) :
    let V : E d → ℂ := fun y => uco_eta s R y • U y
    uco_w d τ (nr y) * (nr y ^ 2 * ‖∑ i, pd i (pd i V) y‖) ^ 2 ≤
      C₀ * (uco_w d τ (nr y) * (nr y * (‖V y‖ ^ 2 + nr y ^ 2 * ∑ i, ‖pd i V y‖ ^ 2))) +
        uco_F d C₀ G τ s R δ U y := by
  intro V
  have hcut : ∀ y, nr y < s ∨ 3 / 2 * R < nr y → V y = 0 ∧ (∀ i, pd i V y = 0) ∧
    ∀ i, pd i (pd i V) y = 0 := uco_cut hs hR U
  have hC₀0 : 0 ≤ C₀ := by rw [hC₀]; positivity
  have hη := uco_eta_smooth (d := d) s R
  have hη1 : |uco_eta s R y| ≤ 1 := by
    have h1 := uco_K_mem (s⁻¹ • y)
    have h2 := uco_K_mem (R⁻¹ • y)
    simp only [uco_eta, uco_chi]
    rw [abs_mul, abs_of_nonneg h2.1, abs_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left h2.1 (by linarith)).trans h2.2
  have hd2 : 0 < 2 * R := by linarith
  have hs2 : 0 < 2 * s := by linarith
  have wR := uco_w_pos (d := d) τ hR
  have ws := uco_w_pos (d := d) τ hs
  have F0 : 0 ≤ uco_F d C₀ G τ s R δ U y := by
    have := uco_chi_nonneg (2 * R) y
    have := uco_chi_nonneg (2 * s) y
    rw [uco_F]; positivity
  by_cases hy1 : nr y < s
  · simpa [hcut y (.inl hy1)] using F0
  by_cases hy2 : 3 / 2 * R < nr y
  · simpa [hcut y (.inr hy2)] using F0
  rw [not_lt] at hy1 hy2
  have hr : 0 < nr y := hs.trans_le hy1
  have hr1 : nr y ≤ 1 := by linarith
  have hr4 : nr y < 4 * R := by linarith
  have wr := uco_w_pos (d := d) τ hr
  have w1 : uco_w d τ (nr y) ≤ uco_w d τ s := (uco_w_anti hd tpos hs hy1 hr1).1
  have x1 : uco_chi (2 * R) y = 1 := uco_chi_one hd2 (by linarith)
  have x2 := uco_chi_nonneg (2 * s) y
  have hQ : 0 ≤ ∑ i, ‖pd i U y‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have main : ∀ g, (∀ i, nr y * |pd i (uco_eta s R) y| ≤ g) →
      (∀ i, nr y ^ 2 * |pd i (pd i (uco_eta s R)) y| ≤ g) →
      uco_w d τ (nr y) * (g ^ 2 * (‖U y‖ ^ 2 + nr y ^ 2 * ∑ i, ‖pd i U y‖ ^ 2)) ≤
        G ^ 2 * (uco_w d τ R * (‖U y‖ ^ 2 + ∑ i, ‖pd i U y‖ ^ 2) + uco_w d τ s *
          (uco_chi (2 * s) y * ‖U y‖ ^ 2 +
            (2 * s) ^ 2 * (uco_chi (2 * s) y * ∑ i, ‖pd i U y‖ ^ 2))) →
      uco_w d τ (nr y) * (nr y ^ 2 * ‖∑ i, pd i (pd i V) y‖) ^ 2 ≤ C₀ * (uco_w d τ (nr y) *
        (nr y * (‖V y‖ ^ 2 + nr y ^ 2 * ∑ i, ‖pd i V y‖ ^ 2))) + uco_F d C₀ G τ s R δ U y := by
    intro g g1 g2 h3
    have h4 := mul_le_mul_of_nonneg_left (uco_pt hη hU (hM y hr4) (hδ y hr4) hr1 hη1
      g1 g2) wr.le
    rw [← hC₀] at h4
    have h5 := mul_le_mul_of_nonneg_left h3 hC₀0
    have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w1 (sq_nonneg δ)) hC₀0
    rw [uco_F]
    simp only [x1, one_mul, mul_one]
    refine h4.trans ?_
    linarith
  have hin : nr y ≤ 2 * s ∨ R ≤ nr y → uco_w d τ (nr y) *
      (‖U y‖ ^ 2 + nr y ^ 2 * ∑ i, ‖pd i U y‖ ^ 2) ≤
        (uco_w d τ R * (‖U y‖ ^ 2 + ∑ i, ‖pd i U y‖ ^ 2) + uco_w d τ s *
          (uco_chi (2 * s) y * ‖U y‖ ^ 2 +
            (2 * s) ^ 2 * (uco_chi (2 * s) y * ∑ i, ‖pd i U y‖ ^ 2))) := by
    rintro (h | h)
    · rw [uco_chi_one hs2 h, one_mul, one_mul]
      refine le_add_of_nonneg_of_le (by positivity) ?_
      gcongr
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      have := (uco_w_anti hd tpos hR h hr1).1
      have h2 : nr y ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
      have h3 := mul_le_mul_of_nonneg_right h2 hQ
      gcongr
      linarith
  by_cases h : nr y ≤ 2 * s ∨ R ≤ nr y
  · refine main G (fun i => (He s R hs hR y i).1) (fun i => (He s R hs hR y i).2) ?_
    have := mul_le_mul_of_nonneg_left (hin h) (sq_nonneg G)
    linarith
  · obtain ⟨h1, h2⟩ := not_or.1 h
    have ho : IsOpen {y : E d | 3 / 2 * s < nr y ∧ nr y < R} :=
      (isOpen_lt continuous_const uco_nr_cont).inter (isOpen_lt uco_nr_cont continuous_const)
    have hm : y ∈ {y : E d | 3 / 2 * s < nr y ∧ nr y < R} := ⟨by linarith, by linarith⟩
    have hev : uco_eta s R =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [ho.mem_nhds hm] with z hz
      rw [uco_eta, uco_chi_zero hs hz.1.le, uco_chi_one hR hz.2.le]; norm_num
    have e1 := fun i => uco_pd_congr hev i
    have e2 := fun i => uco_pd_congr (e1 i) i
    have z1 : ∀ i, pd i (uco_eta s R) y = 0 := fun i => by
      rw [(e1 i).self_of_nhds, uco_pd_const]; rfl
    have z2 : ∀ i, pd i (pd i (uco_eta s R)) y = 0 := fun i => by
      rw [(e2 i).self_of_nhds, uco_pd_const]; exact congrFun (uco_pd_const i (0 : ℝ)) y
    refine main 0 (fun i => by simp [z1 i]) (fun i => by simp [z2 i]) ?_
    rw [zero_pow two_ne_zero, zero_mul, mul_zero]
    positivity

/-- The integral of the error terms. -/
private theorem uco_F_int {M τ s R C₀ G δ Ck : ℝ} {ν : ℂ} (hR : 0 < R) (hR1 : R ≤ 1 / 8)
    (hs : 0 < s) (hsR : 4 * s ≤ R) (hC₀0 : 0 ≤ C₀) (hCk : 0 ≤ Ck) {U : E d → ℂ} {c : E d → E d}
    (hU : ContDiff ℝ ∞ U) (hM : ∀ y, nr y < 4 * R → ∀ i, |c y i| ≤ M)
    (hδ : ∀ y, nr y < 4 * R → ‖Res c ν U y‖ ≤ δ)
    (Hk : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ (U : E d → ℂ) (c : E d → E d) (δ : ℝ), ContDiff ℝ ∞ U →
      (∀ y, nr y < 2 * ρ → ∀ i, |c y i| ≤ M) → (∀ y, nr y < 2 * ρ → ‖Res c ν U y‖ ≤ δ) →
      ρ ^ 2 * ∫ y, uco_chi ρ y * ∑ i, ‖pd i U y‖ ^ 2 ≤
        Ck * ((∫ y in {y | nr y < 2 * ρ}, ‖U y‖ ^ 2) + δ ^ 2)) :
    Integrable (uco_F d C₀ G τ s R δ U) ∧ ∫ y, uco_F d C₀ G τ s R δ U y ≤
      C₀ * (volume.real {y : E d | nr y < 2} + G ^ 2 * (1 + Ck / (2 * R) ^ 2) +
        G ^ 2 * (1 + Ck)) *
        (uco_w d τ R * ((∫ y in {y | nr y < 4 * R}, ‖U y‖ ^ 2) + δ ^ 2) +
          uco_w d τ s * ((∫ y in {y | nr y < 4 * s}, ‖U y‖ ^ 2) + δ ^ 2)) := by
  have cU : Continuous fun y => ‖U y‖ ^ 2 := by have := hU.continuous; fun_prop
  have cQ : Continuous fun y => ∑ i, ‖pd i U y‖ ^ 2 := by
    have := fun i => (fla_pd_smooth hU i).continuous
    fun_prop
  have hd2 : 0 < 2 * R := by linarith
  have hs2 : 0 < 2 * s := by linarith
  have wR := uco_w_pos (d := d) τ hR
  have ws := uco_w_pos (d := d) τ hs
  have J1 : Integrable (uco_chi (2 * R) : E d → ℝ) := by
    simpa using uco_chi_int (d := d) hd2 (continuous_const (y := (1 : ℝ)))
  have J2 := uco_chi_int hd2 cU
  have J3 := uco_chi_int hd2 cQ
  have J4 := uco_chi_int hs2 cU
  have J5 := uco_chi_int hs2 cQ
  have K1 := (J2.add J3).const_mul (uco_w d τ R)
  have K2 := (J4.add (J5.const_mul ((2 * s) ^ 2))).const_mul (uco_w d τ s)
  have K3 := J1.const_mul (uco_w d τ s * δ ^ 2)
  have IF : Integrable (uco_F d C₀ G τ s R δ U) :=
     (K3.add ((K1.add K2).const_mul (G ^ 2))).const_mul C₀
  set I4 := ∫ y in {y | nr y < 4 * R}, ‖U y‖ ^ 2
  set i4 := ∫ y in {y | nr y < 4 * s}, ‖U y‖ ^ 2
  have hI4 : 0 ≤ I4 := integral_nonneg fun _ => sq_nonneg _
  have hi4 : 0 ≤ i4 := integral_nonneg fun _ => sq_nonneg _
  have e4 : 2 * (2 * R) = 4 * R := by ring
  have e4' : 2 * (2 * s) = 4 * s := by ring
  have B1 := uco_chi_vol (d := d) hd2 (by linarith)
  have B2 := uco_bump hd2 cU fun _ => sq_nonneg _
  have B4 := uco_bump hs2 cU fun _ => sq_nonneg _
  have B3 := Hk (2 * R) hd2 (by linarith) U c δ hU (by rwa [e4]) (by rwa [e4])
  have B5 := Hk (2 * s) hs2 (by linarith) U c δ hU
    (fun y hy => hM y (by linarith)) (fun y hy => hδ y (by linarith))
  rw [e4] at B2 B3
  rw [e4'] at B4 B5
  have B3' : ∫ y, uco_chi (2 * R) y * ∑ i, ‖pd i U y‖ ^ 2 ≤
      Ck / (2 * R) ^ 2 * (I4 + δ ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]; exact B3
  have hδ2 := sq_nonneg δ
  refine ⟨IF, ?_⟩
  have : ∫ y, uco_F d C₀ G τ s R δ U y =
    C₀ * (uco_w d τ s * δ ^ 2 * (∫ y : E d, uco_chi (2 * R) y) +
    G ^ 2 * (uco_w d τ R * ((∫ y, uco_chi (2 * R) y * ‖U y‖ ^ 2) +
      ∫ y, uco_chi (2 * R) y * ∑ i, ‖pd i U y‖ ^ 2) + uco_w d τ s *
      ((∫ y, uco_chi (2 * s) y * ‖U y‖ ^ 2) +
      (2 * s) ^ 2 * ∫ y, uco_chi (2 * s) y * ∑ i, ‖pd i U y‖ ^ 2))) := by
    simp only [uco_F]
    rw [integral_const_mul]
    congr 1
    refine (integral_add K3 ((K1.add K2).const_mul (G ^ 2))).trans ?_
    rw [integral_const_mul, integral_const_mul]
    congr 2
    refine (integral_add K1 K2).trans ?_
    rw [integral_const_mul, integral_const_mul]
    congr 2
    · exact integral_add J2 J3
    · refine (integral_add J4 (J5.const_mul _)).trans ?_
      rw [integral_const_mul]
  rw [this]
  calc _ ≤ C₀ * (uco_w d τ s * δ ^ 2 * volume.real {y : E d | nr y < 2} +
        G ^ 2 * (uco_w d τ R * (I4 +
        Ck / (2 * R) ^ 2 * (I4 + δ ^ 2)) + uco_w d τ s * (i4 + Ck * (i4 + δ ^ 2)))) := by
        gcongr
    _ ≤ _ := by
        rw [mul_assoc C₀]
        refine mul_le_mul_of_nonneg_left ?_ hC₀0
        have hD : 0 ≤ Ck / (2 * R) ^ 2 := by positivity
        generalize Ck / (2 * R) ^ 2 = D at *
        generalize uco_w d τ R = a at *
        generalize uco_w d τ s = b at *
        have hG2 := sq_nonneg G
        generalize G ^ 2 = g at *
        generalize δ ^ 2 = e at *
        have hv : 0 ≤ volume.real {y : E d | nr y < 2} := measureReal_nonneg
        generalize volume.real {y : E d | nr y < 2} = v at *
        rw [← sub_nonneg]
        ring_nf
        positivity

/-- The Carleman estimate for a cut off approximate solution. -/
private theorem uco_core (hd : 0 < d) (M : ℝ) (ν : ℂ) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1 / 8) :
    ∃ C τ₁ : ℝ, 0 < C ∧ 0 < τ₁ ∧ ∀ τ, τ₁ ≤ τ → ∀ s, 0 < s → 4 * s ≤ R →
    ∀ (U : E d → ℂ) (c : E d → E d) (δ : ℝ), ContDiff ℝ ∞ U →
    (∀ y, nr y < 4 * R → ∀ i, |c y i| ≤ M) → (∀ y, nr y < 4 * R → ‖Res c ν U y‖ ≤ δ) →
    uco_w d τ (R / 2) * ∫ y in {y | nr y < R / 2}, ‖U y‖ ^ 2 ≤
      C * (uco_w d τ R * ((∫ y in {y | nr y < 4 * R}, ‖U y‖ ^ 2) + δ ^ 2) +
        uco_w d τ s * ((∫ y in {y | nr y < 4 * s}, ‖U y‖ ^ 2) + δ ^ 2)) := by
  obtain ⟨C₁, τ₀, hC₁, hτ₀, Hc⟩ := uco_carl d
  obtain ⟨G, hG, He⟩ := uco_eta_bound d
  obtain ⟨Ck, hCk, Hk⟩ := uco_cacc d M ν
  set v := volume.real {y : E d | nr y < 2}
  have hv : 0 ≤ v := measureReal_nonneg
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = 5 * (4 + 4 * ‖ν‖ ^ 2 + 4 * M ^ 2 * d +
    (2 * |M| * d + d) ^ 2 + 4 * d) := ⟨_, rfl⟩
  have hC₀0 : 0 ≤ C₀ := by rw [hC₀]; positivity
  set CF := C₀ * (v + G ^ 2 * (1 + Ck / (2 * R) ^ 2) + G ^ 2 * (1 + Ck))
  have hCF : 0 ≤ CF := by positivity
  refine ⟨2 / R * (2 * C₁ * CF + 1), max τ₀ (max 1 (2 * C₁ * C₀)), by positivity,
    lt_max_of_lt_left hτ₀, fun τ hτ s hs hsR U c δ hU hM hδ => ?_⟩
  obtain ⟨t0, t1, t2⟩ : τ₀ ≤ τ ∧ 1 ≤ τ ∧ 2 * C₁ * C₀ ≤ τ := by simpa using hτ
  have tpos : 0 ≤ τ := by linarith
  set V : E d → ℂ := fun y => uco_eta s R y • U y
  have hη := uco_eta_smooth (d := d) s R
  have hV : ContDiff ℝ ∞ V := hη.smul hU
  have hcut : ∀ y, nr y < s ∨ 3 / 2 * R < nr y → V y = 0 ∧ (∀ i, pd i V y = 0) ∧
    ∀ i, pd i (pd i V) y = 0 := uco_cut hs hR U
  have carl := Hc τ t0 V hV s (3 / 2 * R) hs (by linarith)
    (fun y hy => (hcut y (.inl hy)).1) fun y hy => (hcut y (.inr hy)).1
  have c0 := uco_nr_cont (d := d)
  have cV := hV.continuous
  have cV1 := fun i => (fla_pd_smooth hV i).continuous
  have cV2 := fun i => (fla_pd_smooth (fla_pd_smooth hV i) i).continuous
  have cU : Continuous fun y => ‖U y‖ ^ 2 := by have := hU.continuous; fun_prop
  have hs2 : 0 < 2 * s := by linarith
  have wpos : ∀ {r : ℝ}, 0 < r → 0 < uco_w d τ r := fun h => uco_w_pos τ h
  have wR := wpos hR
  have ws := wpos hs
  set F : E d → ℝ := uco_F d C₀ G τ s R δ U
  have hpt := uco_F_pt hd hR hR1 tpos hs hsR hU hM hδ He hC₀
  obtain ⟨IF, IFle⟩ := uco_F_int (U := U) (δ := δ) (τ := τ) hR hR1 hs hsR hC₀0 hCk hU hM hδ Hk
  have J4 := uco_chi_int hs2 cU
  have B4 := uco_bump hs2 cU fun _ => sq_nonneg _
  rw [show 2 * (2 * s) = 4 * s by ring] at B4
  set I4 := ∫ y in {y | nr y < 4 * R}, ‖U y‖ ^ 2
  set i4 := ∫ y in {y | nr y < 4 * s}, ‖U y‖ ^ 2
  have hI4 : 0 ≤ I4 := integral_nonneg fun _ => sq_nonneg _
  have hi4 : 0 ≤ i4 := integral_nonneg fun _ => sq_nonneg _
  have hδ2 := sq_nonneg δ
  have IA : Integrable fun y => uco_w d τ (nr y) *
      (nr y * (‖V y‖ ^ 2 + nr y ^ 2 * ∑ i, ‖pd i V y‖ ^ 2)) :=
    uco_w_int τ (by fun_prop) (ρ := 3 / 2 * R) hs (fun y hy => by simp [hcut y (.inl hy)])
      (fun y hy => by simp [hcut y (.inr hy)])
  have IL : Integrable fun y => uco_w d τ (nr y) *
      (nr y * (τ ^ 3 * ‖V y‖ ^ 2 + τ * (nr y ^ 2 * ∑ i, ‖pd i V y‖ ^ 2))) :=
    uco_w_int τ (by fun_prop) (ρ := 3 / 2 * R) hs (fun y hy => by simp [hcut y (.inl hy)])
      (fun y hy => by simp [hcut y (.inr hy)])
  have IR : Integrable fun y => uco_w d τ (nr y) * (nr y ^ 2 * ‖∑ i, pd i (pd i V) y‖) ^ 2 :=
    uco_w_int τ (by fun_prop) (ρ := 3 / 2 * R) hs (fun y hy => by simp [hcut y (.inl hy)])
      (fun y hy => by simp [hcut y (.inr hy)])
  have wn : ∀ y : E d, 0 ≤ uco_w d τ (nr y) := fun y =>
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (uco_nr_nonneg y) _)
  have t3 : τ ≤ τ ^ 3 := le_self_pow₀ t1 (by norm_num)
  have s1 := integral_mono IR ((IA.const_mul C₀).add IF) hpt
  have s2 := (integral_add (IA.const_mul C₀) IF).symm
  rw [integral_const_mul] at s2
  have s3 : τ * ∫ y, uco_w d τ (nr y) *
      (nr y * (‖V y‖ ^ 2 + nr y ^ 2 * ∑ i, ‖pd i V y‖ ^ 2)) ≤ ∫ y, uco_w d τ (nr y) *
      (nr y * (τ ^ 3 * ‖V y‖ ^ 2 + τ * (nr y ^ 2 * ∑ i, ‖pd i V y‖ ^ 2))) := by
    rw [← integral_const_mul]
    refine integral_mono (IA.const_mul τ) IL fun y => ?_
    have a1 := wn y
    have a2 := uco_nr_nonneg y
    calc _ = uco_w d τ (nr y) *
        (nr y * (τ * ‖V y‖ ^ 2 + τ * (nr y ^ 2 * ∑ i, ‖pd i V y‖ ^ 2))) := by ring
      _ ≤ _ := by gcongr
  have s4 : R / 2 * uco_w d τ (R / 2) * ∫ y in {y | nr y < R / 2}, ‖U y‖ ^ 2 ≤
      (∫ y, uco_w d τ (nr y) *
        (nr y * (τ ^ 3 * ‖V y‖ ^ 2 + τ * (nr y ^ 2 * ∑ i, ‖pd i V y‖ ^ 2)))) +
      uco_w d τ s * ∫ y, uco_chi (2 * s) y * ‖U y‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_indicator (uco_meas _),
      ← integral_add IL (J4.const_mul _)]
    refine integral_mono ((uco_intOn (cU.const_mul _) _).integrable_indicator (uco_meas _))
      (IL.add (J4.const_mul _)) fun y => ?_
    have a1 := wn y
    have a2 := uco_nr_nonneg y
    have a3 := uco_chi_nonneg (2 * s) y
    by_cases hy : nr y < R / 2
    · rw [indicator_of_mem (show y ∈ {y : E d | nr y < R / 2} from hy)]
      simp only []
      by_cases h : nr y ≤ 2 * s
      · rw [uco_chi_one hs2 h, one_mul]
        refine le_add_of_nonneg_of_le (by positivity) ?_
        have h2 := (uco_w_anti hd tpos hs (r' := R / 2) (by linarith) (by linarith)).1
        have h3 := (wpos (half_pos hR)).le
        have : R / 2 * uco_w d τ (R / 2) ≤ uco_w d τ s := by nlinarith
        gcongr
      · rw [not_le] at h
        refine le_add_of_le_of_nonneg ?_ (by positivity)
        have h2 := (uco_w_anti hd tpos (hs2.trans h) (r' := R / 2) hy.le (by linarith)).2
        have hVU : V y = U y := by
          simp only [V, uco_eta]
          rw [uco_chi_zero hs (by linarith), uco_chi_one hR (by linarith)]; simp
        rw [hVU]
        have h3 : (1 : ℝ) ≤ τ ^ 3 := one_le_pow₀ t1
        calc _ ≤ nr y * uco_w d τ (nr y) * ‖U y‖ ^ 2 := by gcongr
          _ = uco_w d τ (nr y) * (nr y * (1 * ‖U y‖ ^ 2 + 0)) := by ring
          _ ≤ _ := by gcongr; positivity
    · rw [indicator_of_notMem (show y ∉ {y : E d | nr y < R / 2} from hy)]
      simp only []
      positivity
  have hA0 : 0 ≤ ∫ y, uco_w d τ (nr y) *
      (nr y * (‖V y‖ ^ 2 + nr y ^ 2 * ∑ i, ‖pd i V y‖ ^ 2)) :=
    integral_nonneg fun y => by
      have a1 := wn y
      have a2 := uco_nr_nonneg y
      positivity
  have hS1 : 0 ≤ uco_w d τ R * (I4 + δ ^ 2) := by positivity
  have hS2 : uco_w d τ s * i4 ≤ uco_w d τ s * (i4 + δ ^ 2) := by gcongr; linarith
  have s5 := mul_le_mul_of_nonneg_left (s1.trans s2.symm.le) hC₁.le
  have s6 := mul_le_mul_of_nonneg_left IFle hC₁.le
  have s7 := mul_le_mul_of_nonneg_left B4 ws.le
  have s8 := mul_le_mul_of_nonneg_right t2 hA0
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hR]
  linarith

end

section

/-! A Sobolev inequality on sets of finite measure and scaled cutoff functions. -/

variable {d : ℕ}

private theorem fla_sob_one {f : E 1 → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (x : E 1) :
    ‖f x‖ₑ ≤ ∫⁻ y, ‖fderiv ℝ f y‖ₑ := by
  let L : ℝ →L[ℝ] E 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  have hL : ‖L 1‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp [L]
  have e : IsClosedEmbedding L :=
    (Homeomorph.funUnique (Fin 1) ℝ).symm.isClosedEmbedding
  have h1 := HasCompactSupport.eNorm_le_lintegral_Ici_deriv (hf.comp L.contDiff)
    (hs.comp_isClosedEmbedding e) (x 0)
  have hx : L (x 0) = x := by ext i; simp [L, Subsingleton.elim i 0]
  rw [Function.comp_apply, hx] at h1
  refine h1.trans ((lintegral_mono' Measure.restrict_le_self fun t => ?_).trans_eq
    ((volume_preserving_funUnique (Fin 1) ℝ).symm.lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _) fun y => ‖fderiv ℝ f y‖ₑ))
  have h2 : deriv (f ∘ L) t = fderiv ℝ f (L t) (L 1) :=
    ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t L.hasDerivAt).deriv
  change _ ≤ ‖fderiv ℝ f (L t)‖ₑ
  rw [h2]
  exact eNorm_le_iff_norm_le.2 ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hL))

private theorem fla_sob (hd : 0 < d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E d → ℝ, ContDiff ℝ 1 f →
    HasCompactSupport f → ∀ A : Set (E d), volume A ≠ ⊤ →
      ∫ x in A, ‖f x‖ ≤ C * volume.real A ^ (1 / d : ℝ) * ∫ x, ‖fderiv ℝ f x‖ := by
  have H : ∃ C : ℝ≥0, ∀ f : E d → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      ∀ A : Set (E d), ∫⁻ x in A, ‖f x‖ₑ ≤
        C * volume A ^ (1 / d : ℝ) * ∫⁻ x, ‖fderiv ℝ f x‖ₑ := by
    obtain rfl | h2 : d = 1 ∨ 2 ≤ d := by omega
    · refine ⟨1, fun f hf hs A => (lintegral_mono fun x => fla_sob_one hf hs x).trans ?_⟩
      simp [mul_comm]
    · have hc : NNReal.HolderConjugate (Module.finrank ℝ (E d)) (NNReal.conjExponent d) := by
        rw [Module.finrank_fin_fun]; exact .conjExponent (by exact_mod_cast h2)
      refine ⟨eLpNormLESNormFDerivOneConst (volume : Measure (E d))
        (NNReal.conjExponent d), fun f hf hs A => ?_⟩
      have h1 := eLpNorm_le_eLpNorm_fderiv_one (volume : Measure (E d)) hf hs hc
      have h3 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict A)
        (p := 1) (q := NNReal.conjExponent d) (by exact_mod_cast hc.symm.lt.le)
        hf.continuous.aestronglyMeasurable
      have h4 : 1 / (1 : ℝ≥0∞).toReal - 1 / (NNReal.conjExponent d : ℝ≥0∞).toReal = 1 / d := by
        have := hc.symm.coe.one_sub_inv
        rw [Module.finrank_fin_fun] at this
        simpa using this
      rw [h4, Measure.restrict_apply_univ,
        eLpNorm_one_eq_lintegral_eNorm hf.continuous.aestronglyMeasurable] at h3
      rw [eLpNorm_one_eq_lintegral_eNorm (by fun_prop)] at h1
      refine h3.trans ((mul_le_mul_left ((eLpNorm_mono_measure _
        Measure.restrict_le_self).trans h1) _).trans_eq (by ring))
  obtain ⟨C, hC⟩ := H
  refine ⟨C, C.2, fun f hf hs A hA => ?_⟩
  have i1 := hf.continuous.integrable_of_hasCompactSupport (μ := volume) hs
  have i2 := (hf.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (μ := volume)
    (hs.fderiv (𝕜 := ℝ))
  have h := hC f hf hs A
  rw [← ofReal_integral_norm_eq_lintegral_eNorm i1.integrableOn,
    ← ofReal_integral_norm_eq_lintegral_eNorm i2, ← ENNReal.ofReal_toReal (a := volume A) hA,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

private theorem fla_pd_scale {f : E d → ℝ} (s : ℝ) (y : E d) (i : Fin d) :
    pd i (fun x => f (s • (x - y))) = fun x => s * pd i f (s • (x - y)) := by
  funext x
  rw [pd, fderiv_comp_sub (f := fun z => f (s • z)), fderiv_comp_smul]
  rfl

private theorem fla_cut (d : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (y : E d) (r : ℝ), 0 < r → ∃ χ : E d → ℝ,
    ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
    (∀ x ∈ Metric.closedBall y r, χ x = 1) ∧
    (∀ x ∉ Metric.closedBall y (2 * r), χ x = 0 ∧ ∀ i, pd i χ x = 0 ∧ pd i (pd i χ) x = 0) ∧
    ∀ i x, |pd i χ x| ≤ K / r ∧ |pd i (pd i χ) x| ≤ K / r ^ 2 := by
  let φ : ContDiffBump (0 : E d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have h1 : ContDiff ℝ ∞ φ := φ.contDiff
  choose C hC using fun i => (fla_pd_supp φ.hasCompactSupport i).exists_bound_of_continuous
    (fla_pd_smooth h1 i).continuous
  choose D hD using fun i => (fla_pd_supp (fla_pd_supp φ.hasCompactSupport i)
    i).exists_bound_of_continuous (fla_pd_smooth (fla_pd_smooth h1 i) i).continuous
  have C0 := fun i => (norm_nonneg _).trans (hC i 0)
  have D0 := fun i => (norm_nonneg _).trans (hD i 0)
  have hK : ∀ i, C i + D i ≤ ∑ i, (C i + D i) := fun i =>
    Finset.single_le_sum (f := fun i => C i + D i) (fun i _ => add_nonneg (C0 i) (D0 i))
      (Finset.mem_univ i)
  refine ⟨∑ i, (C i + D i), Finset.sum_nonneg fun i _ => add_nonneg (C0 i) (D0 i),
    fun y r hr => ?_⟩
  have hn : ∀ x, ‖r⁻¹ • (x - y)‖ = dist x y / r := fun x => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), dist_eq_norm]; ring
  have hsu : tsupport (fun x => φ (r⁻¹ • (x - y))) ⊆ Metric.closedBall y (2 * r) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    have : r⁻¹ • (x - y) ∈ Metric.ball (0 : E d) 2 := φ.support_eq ▸ hx
    rw [mem_ball_zero_iff, hn, div_lt_iff₀ hr] at this
    exact this.le
  refine ⟨fun x => φ (r⁻¹ • (x - y)), h1.comp (by fun_prop),
    (isCompact_closedBall y (2 * r)).of_isClosed_subset (isClosed_tsupport _) hsu,
    fun x => φ.nonneg, fun x => φ.le_one, fun x hx => φ.one_of_mem_closedBall ?_,
    fun x hx => ?_, fun i x => ?_⟩
  · rw [mem_closedBall_zero_iff, hn]
    exact (div_le_one hr).2 hx
  · have h2 := fun i => (tsupport_fderiv_apply_subset ℝ (f := fun x => φ (r⁻¹ • (x - y)))
      (Pi.single i 1)).trans hsu
    exact ⟨image_eq_zero_of_notMem_tsupport (f := fun x => φ (r⁻¹ • (x - y)))
      fun h => hx (hsu h), fun i =>
      ⟨image_eq_zero_of_notMem_tsupport fun h => hx (h2 i h),
        image_eq_zero_of_notMem_tsupport fun h =>
          hx (h2 i (tsupport_fderiv_apply_subset ℝ (Pi.single i 1) h))⟩⟩
  · have e : pd i (pd i fun x => φ (r⁻¹ • (x - y))) x =
        r⁻¹ * (r⁻¹ * pd i (pd i φ) (r⁻¹ • (x - y))) := by
      have : pd i (fun x => φ (r⁻¹ • (x - y))) =
          fun x => (fun z => r⁻¹ * pd i φ z) (r⁻¹ • (x - y)) := fla_pd_scale _ _ _
      rw [this, fla_pd_scale (f := fun z => r⁻¹ * pd i φ z)]
      change r⁻¹ * fderiv ℝ (fun z => r⁻¹ * pd i φ z) (r⁻¹ • (x - y)) (Pi.single i 1) = _
      rw [fderiv_const_mul ((fla_pd_smooth h1 i).differentiable (by simp) _)]
      rfl
    rw [e, fla_pd_scale, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hr)]
    have a1 := (hC i (r⁻¹ • (x - y))).trans ((le_add_of_nonneg_right (D0 i)).trans (hK i))
    have a2 := (hD i (r⁻¹ • (x - y))).trans ((le_add_of_nonneg_left (C0 i)).trans (hK i))
    have r0 := inv_pos.2 hr
    constructor
    · rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left a1 r0.le
    · rw [div_eq_inv_mul, ← inv_pow, pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a2 r0.le) r0.le

end

section

/-! The mean square of a solution over a ball is controlled by the measure of the set where the
solution does not vanish. -/

variable {d : ℕ}

private theorem fla_norm_le (L : E d →L[ℝ] ℝ) : ‖L‖ ≤ ∑ i, |L (Pi.single i 1)| := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun x => ?_
  have h : L x = ∑ i, x i * L (Pi.single i 1) := by
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, mul_comm, Real.norm_eq_abs (L _)]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (abs_nonneg _)

/-- Bound in `L¹` for the gradient of a localised square. -/
private theorem fla_grad {c : E d → E d} {ν : ℂ} {U : E d → ℂ} (hU : ContDiff ℝ ∞ U) {χ : E d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (h0 : ∀ x, 0 ≤ χ x) (h1 : ∀ x, χ x ≤ 1)
    {K M ε r : ℝ} {y : E d} (hr : 0 < r) (hr1 : r ≤ 1)
    (hB : ∀ x ∉ Metric.closedBall y (2 * r),
      χ x = 0 ∧ ∀ i, pd i χ x = 0 ∧ pd i (pd i χ) x = 0)
    (hK : ∀ i x, |pd i χ x| ≤ K / r ∧ |pd i (pd i χ) x| ≤ K / r ^ 2)
    (hM : ∀ x ∈ Metric.closedBall y (2 * r), ∀ i, |c x i| ≤ M)
    (hε : ∀ x ∈ Metric.closedBall y (2 * r), ‖Res c ν U x‖ ≤ ε) :
    ∫ x, ‖fderiv ℝ (fun x => χ x * ‖U x‖ ^ 2) x‖ ≤
      (2 * d * K + d + (4 * ‖ν‖ + 4 * d * M ^ 2 + 2)) / r *
          (∫ x in Metric.closedBall y (2 * r), ‖U x‖ ^ 2) +
        2 * ε ^ 2 * volume.real (Metric.closedBall y (2 * r)) := by
  set B := Metric.closedBall y (2 * r)
  set N := 4 * ‖ν‖ + 4 * d * M ^ 2 + 2
  have hN : 0 ≤ N := by positivity
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hBt : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hw : ContDiff ℝ ∞ fun x => ‖U x‖ ^ 2 := hU.norm_sq ℝ
  have hf : ContDiff ℝ ∞ fun x => χ x * ‖U x‖ ^ 2 := hχ.mul hw
  have c1 := fun i => (fla_pd_smooth hU i).continuous
  have hw' := hw.continuous
  have hχ' := hχ.continuous
  have hm : ∀ x, χ x ≠ 0 → x ∈ B := fun x hx => by_contra fun h => hx (hB x h).1
  have i0 : IntegrableOn (fun x => ‖U x‖ ^ 2) B :=
    hw'.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have i1 : Integrable fun x => χ x * ∑ i, ‖pd i U x‖ ^ 2 :=
    (hχ'.mul (by fun_prop)).integrable_of_hasCompactSupport hs.mul_right
  have hI : 0 ≤ ∫ x in B, ‖U x‖ ^ 2 := integral_nonneg fun _ => by positivity
  have hχB : ∫ x, χ x ≤ volume.real B := by
    rw [← integral_indicator_one hBm]
    refine integral_mono (hχ'.integrable_of_hasCompactSupport hs)
      ((integrable_indicator_iff hBm).2 (integrableOn_const hBt)) fun x => ?_
    by_cases hx : x ∈ B
    · simpa [hx] using h1 x
    · simp [hx, (hB x hx).1]
  have hC := fla_cacc hU hχ hs h0 (fun x hx => hM x (hm x hx)) (fun x hx => hε x (hm x hx))
  have hC1 : ∫ x, ((∑ i, pd i (pd i χ) x) + N * χ x) * ‖U x‖ ^ 2 ≤
      (d * K / r ^ 2 + N) * ∫ x in B, ‖U x‖ ^ 2 := by
    rw [← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B)
      fun x hx => by simp [(hB x hx).1, (hB x hx).2]]
    have c3 := fun i => (fla_pd_smooth (fla_pd_smooth hχ i) i).continuous
    refine setIntegral_mono (Continuous.continuousOn (by fun_prop)
      |>.integrableOn_compact (isCompact_closedBall _ _)) (i0.const_mul _) fun x => ?_
    refine mul_le_mul_of_nonneg_right (add_le_add ?_ (mul_le_of_le_one_right hN (h1 x)))
      (by positivity)
    refine (Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hK i x).2).trans_eq ?_
    simp [mul_div_assoc]
  have pt : ∀ x, ‖fderiv ℝ (fun x => χ x * ‖U x‖ ^ 2) x‖ ≤
      B.indicator (fun x => (d * (K + 1) / r) * ‖U x‖ ^ 2) x +
        r * (χ x * ∑ i, ‖pd i U x‖ ^ 2) := fun x => by
    have e : ∀ i, fderiv ℝ (fun x => χ x * ‖U x‖ ^ 2) x (Pi.single i 1) =
        χ x * (2 * inner ℝ (U x) (pd i U x)) + ‖U x‖ ^ 2 * pd i χ x := fun i => by
      rw [fderiv_fun_mul (hχ.differentiable (by simp) _) (hw.differentiable (by simp) _)]
      have := congrFun (fla_pd_sq hU i) x
      rw [pd] at this
      simp [this, pd]
    refine (fla_norm_le _).trans ?_
    simp_rw [e]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, Finset.mul_sum, Finset.mul_sum]
      have : (d * (K + 1) / r) * ‖U x‖ ^ 2 = ∑ _i : Fin d, ((K + 1) / r) * ‖U x‖ ^ 2 := by
        simp; ring
      rw [this, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (h0 x), abs_two,
        abs_of_nonneg (sq_nonneg ‖U x‖)]
      have a1 := mul_le_mul_of_nonneg_left (hK i x).1 (sq_nonneg ‖U x‖)
      have a2 := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (U x) (pd i U x)) (h0 x)
      have a3 : 2 * (‖U x‖ * ‖pd i U x‖) ≤ ‖U x‖ ^ 2 / r + r * ‖pd i U x‖ ^ 2 := by
        have : ‖U x‖ ^ 2 / r + r * ‖pd i U x‖ ^ 2 - 2 * (‖U x‖ * ‖pd i U x‖) =
            (‖U x‖ - r * ‖pd i U x‖) ^ 2 / r := by field
        linarith [div_nonneg (sq_nonneg (‖U x‖ - r * ‖pd i U x‖)) hr.le]
      have a4 := mul_le_mul_of_nonneg_left a3 (h0 x)
      have a5 : χ x * (‖U x‖ ^ 2 / r) ≤ ‖U x‖ ^ 2 / r :=
        mul_le_of_le_one_left (by positivity) (h1 x)
      have a6 : (K + 1) / r * ‖U x‖ ^ 2 = ‖U x‖ ^ 2 * (K / r) + ‖U x‖ ^ 2 / r := by ring
      rw [a6]
      linarith
    · simp [hx, (hB x hx).1, (hB x hx).2]
  have hint := (integrable_indicator_iff hBm).2 (i0.const_mul (d * (K + 1) / r))
  have hfin := integral_mono ((hf.continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport
    ((hs.mul_right.fderiv (𝕜 := ℝ)).norm)) (hint.add (i1.const_mul r)) pt
  rw [integral_add' hint (i1.const_mul r), integral_indicator hBm, integral_const_mul,
    integral_const_mul] at hfin
  have b1 := mul_le_mul_of_nonneg_left (hC.trans (add_le_add hC1
    (mul_le_mul_of_nonneg_left hχB (by positivity)))) hr.le
  have b2 : r * (2 * ε ^ 2 * volume.real B) ≤ 2 * ε ^ 2 * volume.real B :=
    mul_le_of_le_one_left (by positivity) hr1
  have b3 : r * N ≤ N / r := by
    have : r * r ≤ 1 := by nlinarith
    rw [le_div_iff₀ hr]; nlinarith
  have b4 := mul_le_mul_of_nonneg_right b3 hI
  have b5 : r * (d * K / r ^ 2) = d * K / r := by field
  have b6 : (2 * d * K + d + N) / r = d * (K + 1) / r + d * K / r + N / r := by ring
  rw [b6]
  linear_combination hfin + b1 + b2 + b4 + (∫ x in B, ‖U x‖ ^ 2) * b5

end

section

/-! A solution is flat at almost every zero. -/

variable {d : ℕ}

private theorem fla_step (hd : 0 < d) {c : E d → E d} (hc : ContDiffOn ℝ 1 c (orthant d)) {ν : ℂ}
    {u : E d → ℂ} (hu : ContinuousOn u (orthant d)) (hA : Appr c ν u) {a b : E d}
    (ha : ∀ i, 0 < a i) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (y : E d) (r : ℝ), 0 < r → r ≤ 1 →
      Metric.closedBall y (2 * r) ⊆ Icc a b → ∫ x in Metric.closedBall y r, ‖u x‖ ^ 2 ≤
        K * (volume.real (Metric.closedBall y (2 * r) ∩ {x | u x = 0}ᶜ) ^ (1 / d : ℝ) / r) *
          ∫ x in Metric.closedBall y (2 * r), ‖u x‖ ^ 2 := by
  have hab : Icc a b ⊆ orthant d := fun x hx i => (ha i).trans_le (hx.1 i)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn.mono hab)
  obtain ⟨U, hU, hU1, hU2⟩ := hA a b ha
  obtain ⟨K, hK, hcut⟩ := fla_cut d
  obtain ⟨S, hS, hsob⟩ := fla_sob hd
  set L := 2 * d * K + d + (4 * ‖ν‖ + 4 * d * M ^ 2 + 2)
  have hL : 0 ≤ L := by positivity
  refine ⟨4 * S * L, by positivity, fun y r hr hr1 hyr => ?_⟩
  obtain ⟨χ, k1, k2, k3, k4, k5, k6, k7⟩ := hcut y r hr
  set B := Metric.closedBall y (2 * r)
  set A := B ∩ {x | u x = 0}ᶜ
  set α := volume.real A ^ (1 / d : ℝ)
  have hα : 0 ≤ α := by positivity
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hBt : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hAB : A ⊆ B := inter_subset_left
  have hAt : volume A ≠ ⊤ := measure_ne_top_of_subset hAB hBt
  have huB : ContinuousOn u B := hu.mono (hyr.trans hab)
  have hAm : MeasurableSet A := by
    obtain ⟨V, hV, e⟩ := continuousOn_iff'.1 huB {0}ᶜ isOpen_compl_singleton
    have : A = V ∩ B := by rw [← e, inter_comm]; rfl
    exact this ▸ hV.measurableSet.inter hBm
  have i0 : IntegrableOn (fun x => ‖u x‖ ^ 2) B :=
    (huB.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)
  have i1 : IntegrableOn (fun x => χ x * ‖u x‖ ^ 2) B :=
    (k1.continuous.continuousOn.mul (huB.norm.pow 2)).integrableOn_compact
      (isCompact_closedBall _ _)
  have hrB : Metric.closedBall y r ⊆ B := Metric.closedBall_subset_closedBall (by linarith)
  have s1 : ∫ x in Metric.closedBall y r, ‖u x‖ ^ 2 ≤ ∫ x in A, χ x * ‖u x‖ ^ 2 := by
    have hz : ∀ x ∈ B \ A, χ x * ‖u x‖ ^ 2 = 0 := fun x hx => by
      have : u x = 0 := by_contra fun h => hx.2 ⟨hx.1, h⟩
      simp [this]
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hBm hAB hz,
      setIntegral_congr_fun (g := fun x => χ x * ‖u x‖ ^ 2)
        measurableSet_closedBall fun x hx => by simp [k5 x hx]]
    exact integral_mono_measure (Measure.restrict_mono hrB le_rfl)
      (ae_of_all _ fun x => mul_nonneg (k3 x) (sq_nonneg _)) i1
  set I := ∫ x in B, ‖u x‖ ^ 2
  set Q := 4 * S * α * (L / r) * volume.real B + 4 * S * α * volume.real B + 2 * volume.real A
  have key : ∀ ε : ℝ, 0 < ε → ∫ x in Metric.closedBall y r, ‖u x‖ ^ 2 ≤
      4 * S * L * (α / r) * I + ε ^ 2 * Q := fun ε hε => by
    obtain ⟨j, h1, h2⟩ := ((Metric.tendstoUniformlyOn_iff.1 hU1 ε hε).and
      (Metric.tendstoUniformlyOn_iff.1 hU2 ε hε)).exists
    have sq : ∀ z w : ℂ, ‖z - w‖ ≤ ε → ‖z‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * ε ^ 2 := fun z w h => by
      have := norm_le_norm_add_norm_sub' z w
      nlinarith [norm_nonneg z, norm_nonneg w, norm_nonneg (z - w), sq_nonneg (‖w‖ - ε)]
    have cU := (hU j).continuous
    have hf : ContDiff ℝ 1 fun x => χ x * ‖U j x‖ ^ 2 :=
      (k1.mul ((hU j).norm_sq ℝ)).of_le (by simp)
    have hg := fla_grad (hU j) k1 k2 k3 k4 hr hr1 k6 k7
      (fun x hx i => (norm_le_pi_norm (c x) i).trans (hM x (hyr hx)))
      (fun x hx => by simpa using (h2 x (hyr hx)).le)
    have t1 := hsob _ hf k2.mul_right A hAt
    have t2 : ∫ x in B, ‖U j x‖ ^ 2 ≤ 2 * I + 2 * ε ^ 2 * volume.real B := by
      have iU : IntegrableOn (fun x => ‖U j x‖ ^ 2) B :=
        (cU.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
      have := setIntegral_mono_on iU ((i0.const_mul 2).add
        (integrableOn_const (C := 2 * ε ^ 2) hBt)) hBm fun x hx =>
          sq (U j x) (u x) (by rw [← dist_eq_norm, dist_comm]; exact (h1 x (hyr hx)).le)
      rw [integral_add' (i0.const_mul 2) (integrableOn_const hBt), integral_const_mul,
        setIntegral_const, smul_eq_mul] at this
      linarith
    have i2 : IntegrableOn (fun x => ‖χ x * ‖U j x‖ ^ 2‖) A :=
      (hf.continuous.norm.continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).mono_set hAB
    have t3 : ∫ x in A, χ x * ‖u x‖ ^ 2 ≤
        2 * (∫ x in A, ‖χ x * ‖U j x‖ ^ 2‖) + 2 * ε ^ 2 * volume.real A := by
      have := setIntegral_mono_on (i1.mono_set hAB) ((i2.const_mul 2).add
          (integrableOn_const (C := 2 * ε ^ 2) hAt)) hAm fun x hx => by
        rw [Pi.add_apply, Real.norm_of_nonneg (mul_nonneg (k3 x) (sq_nonneg _))]
        have := mul_le_mul_of_nonneg_left (sq (u x) (U j x)
          (by rw [← dist_eq_norm]; exact (h1 x (hyr (hAB hx))).le)) (k3 x)
        nlinarith [mul_le_mul_of_nonneg_right (k4 x) (sq_nonneg ε)]
      rw [integral_add' (i2.const_mul 2) (integrableOn_const hAt), integral_const_mul,
        setIntegral_const, smul_eq_mul] at this
      linarith
    have t4 := mul_le_mul_of_nonneg_left (hg.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left t2 (div_nonneg hL hr.le)) _)) (mul_nonneg hS hα)
    calc _ ≤ _ := s1.trans t3
      _ ≤ 2 * (S * α * (L / r * (2 * I + 2 * ε ^ 2 * volume.real B) +
          2 * ε ^ 2 * volume.real B)) + 2 * ε ^ 2 * volume.real A := by
        linarith [t1.trans t4]
      _ = _ := by simp only [Q]; ring
  have lim : Tendsto (fun ε : ℝ => 4 * S * L * (α / r) * I + ε ^ 2 * Q) (𝓝[>] 0)
      (𝓝 (4 * S * L * (α / r) * I + 0 ^ 2 * Q)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  simpa using ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

/-- Decay by a fixed factor at every halving gives a power bound. -/
private theorem fla_iter {J : ℝ → ℝ} {R M : ℝ} (hR : 0 < R) (hM : ∀ r, r ≤ 2 * R → J r ≤ M)
    (hM0 : 0 ≤ M) (m : ℕ) (h : ∀ r, 0 < r → r ≤ R → J r ≤ (1 / 2) ^ m * J (2 * r)) (r : ℝ)
    (hr : 0 < r) (hr2 : r ≤ R) : J r ≤ M / R ^ m * r ^ m := by
  have key : ∀ n : ℕ, ∀ r, R / 2 ^ n < r → r ≤ 2 * R → J r ≤ M / R ^ m * r ^ m := by
    intro n
    induction n with
    | zero =>
      intro r h1 h2
      rw [pow_zero, div_one] at h1
      refine (hM r h2).trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le h1.le m) hM0
    | succ n ih =>
      intro r h1 h2
      have r0 : 0 < r := lt_trans (by positivity) h1
      by_cases h3 : r ≤ R
      · refine (h r r0 h3).trans ((mul_le_mul_of_nonneg_left (ih (2 * r) ?_ (by linarith))
          (by positivity)).trans_eq ?_)
        · rw [pow_succ, ← div_div, div_lt_iff₀ two_pos] at h1; linarith
        · rw [mul_pow, one_div, inv_pow]; field
      · exact ih r ((div_le_self hR.le (one_le_pow₀ one_le_two)).trans_lt (not_le.1 h3)) h2
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / r) one_lt_two
  exact key n r ((div_lt_comm₀ hr (by positivity)).1 hn) (by linarith)

/-- A solution is flat at almost every zero. -/
private theorem flat_ae (hd : 0 < d) {c : E d → E d} (hc : ContDiffOn ℝ 1 c (orthant d)) {ν : ℂ}
    {u : E d → ℂ}
    (hu : ContinuousOn u (orthant d)) (hA : Appr c ν u) :
    ∀ᵐ x₀ ∂volume.restrict (orthant d), u x₀ = 0 → Flat u x₀ := by
  have hO : IsOpen (orthant d) := by
    simp only [orthant, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  set Z := orthant d ∩ {x | u x = 0}
  have hZ : MeasurableSet Z := by
    have h1 : IsOpen (orthant d ∩ u ⁻¹' {0}ᶜ) := hu.isOpen_inter_preimage hO
      isOpen_compl_singleton
    have : Z = orthant d \ (orthant d ∩ u ⁻¹' {0}ᶜ) := by ext x; simp [Z]
    exact this ▸ hO.measurableSet.diff h1.measurableSet
  have hae := (ae_restrict_iff' hZ).1
    (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div.{0, 0} volume Z 1)
  refine (ae_restrict_iff' hO.measurableSet).2 (hae.mono fun y hy hyO hy0 m => ?_)
  obtain ⟨ρ, hρ, hρO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hyO)
  have hbox : Metric.closedBall y ρ = Icc (y - fun _ => ρ : E d) (y + fun _ => ρ : E d) := by
    ext x
    simp [dist_pi_le_iff hρ.le, Real.dist_eq, abs_le, Pi.le_def, forall_and, add_comm]
  have hya : (y - fun _ => ρ : E d) ∈ orthant d := hρO (hbox.symm ▸ left_mem_Icc.2
    fun i => by simp only [Pi.sub_apply, Pi.add_apply]; linarith)
  obtain ⟨K, hK, hstep⟩ := fla_step hd hc hu hA (b := (y + fun _ => ρ : E d)) hya
  have hlim : Tendsto (fun r : ℝ => volume (Z ∩ Metric.closedBall y (2 * r)) /
      volume (Metric.closedBall y (2 * r))) (𝓝[>] 0) (𝓝 1) := hy ⟨hyO, hy0⟩ (fun _ => y) _
    (tendsto_nhdsWithin_iff.2 ⟨by
      simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun r hr => mul_pos two_pos hr⟩)
    (eventually_nhdsWithin_of_forall fun r hr => Metric.mem_closedBall_self
      (by have := mem_Ioi.1 hr; positivity))
  have hq : Tendsto (fun r : ℝ => K * (4 * (1 - (volume (Z ∩ Metric.closedBall y (2 * r)) /
      volume (Metric.closedBall y (2 * r))).toReal) ^ (1 / d : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (((((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim).const_sub 1).rpow_const
      (p := (1 / d : ℝ)) (Or.inr (by positivity))).const_mul 4).const_mul K
    simpa [Real.zero_rpow, hd.ne'] using h1
  obtain ⟨r₁, hr₁, hr₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hq.eventually_le_const (u := (1 / 2 : ℝ) ^ m) (by positivity))
  have hi : IntegrableOn (fun x => ‖u x‖ ^ 2) (Metric.closedBall y ρ) :=
    ((hu.mono hρO).norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)
  have mono : ∀ (s : Set (E d)) (t : ℝ), t ≤ ρ → s ⊆ Metric.closedBall y t →
      ∫ x in s, ‖u x‖ ^ 2 ≤ ∫ x in Metric.closedBall y t, ‖u x‖ ^ 2 := fun s t ht hs =>
    integral_mono_measure (Measure.restrict_mono hs le_rfl) (ae_of_all _ fun x => sq_nonneg _)
      (hi.mono_set (Metric.closedBall_subset_closedBall ht))
  set R := min (r₁ / 2) (min 1 (ρ / 2))
  have hr₁' : 0 < r₁ := hr₁
  have R0 : 0 < R := by positivity
  have R1 : R ≤ r₁ / 2 := min_le_left _ _
  have R2 : R ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have R3 : R ≤ ρ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hJ := fla_iter (J := fun r => ∫ x in Metric.closedBall y r, ‖u x‖ ^ 2) R0
    (fun r hr => mono _ ρ le_rfl (Metric.closedBall_subset_closedBall (by linarith)))
    (integral_nonneg fun _ => sq_nonneg _) m fun r hr hrR => ?_
  · refine ⟨_, R, R0, fun r hr hrR => (mono _ r (by linarith) fun x hx => ?_).trans
      (hJ r hr hrR)⟩
    refine (dist_pi_le_iff hr.le).2 fun i => le_trans ?_ (le_of_lt hx)
    rw [Real.dist_eq]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => (x - y) i ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i))
  · have hBO : Metric.closedBall y (2 * r) ⊆ Metric.closedBall y ρ :=
      Metric.closedBall_subset_closedBall (by linarith)
    refine (hstep y r hr (hrR.trans R2) (hbox ▸ hBO)).trans
      (mul_le_mul_of_nonneg_right (le_of_eq_of_le ?_ (hr₂ ⟨hr, by linarith⟩))
        (integral_nonneg fun _ => sq_nonneg _))
    have hV : volume.real (Metric.closedBall y (2 * r)) = (4 * r) ^ d := by
      rw [measureReal_def, Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin,
        ENNReal.toReal_ofReal (by positivity)]
      ring
    have e1 : Metric.closedBall y (2 * r) ∩ {x | u x = 0}ᶜ =
        Metric.closedBall y (2 * r) \ (Z ∩ Metric.closedBall y (2 * r)) := by
      ext x
      have := fun h => hρO (hBO (a := x) h)
      simp only [Z, mem_inter_iff, Set.mem_sdiff, mem_compl_iff, mem_ofPred_eq]
      tauto
    have e2 : volume.real (Metric.closedBall y (2 * r) ∩ {x | u x = 0}ᶜ) =
        (4 * r) ^ d * (1 - (volume (Z ∩ Metric.closedBall y (2 * r)) /
          volume (Metric.closedBall y (2 * r))).toReal) := by
      rw [e1, measureReal_sdiff inter_subset_right (hZ.inter measurableSet_closedBall)
        measure_closedBall_lt_top.ne,
        ENNReal.toReal_div, ← measureReal_def, ← measureReal_def, hV]
      field
    have e3 : (volume (Z ∩ Metric.closedBall y (2 * r)) /
        volume (Metric.closedBall y (2 * r))).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by
        simpa using ENNReal.div_le_of_le_mul (by simpa using measure_mono inter_subset_right))
    rw [e2, Real.mul_rpow (by positivity) (by linarith), one_div,
      Real.pow_rpow_inv_natCast (by positivity) hd.ne']
    field

end

section

/-! Unique continuation, part 4: `flat_zero` and `ucp`. -/

variable {d : ℕ}

private theorem uco_open (x₀ : E d) (ρ : ℝ) : IsOpen {x : E d | nr (x - x₀) < ρ} :=
  isOpen_lt (uco_nr_cont.comp (continuous_id.sub continuous_const)) continuous_const

private theorem uco_shift (f : E d → ℝ) (x₀ : E d) (ρ : ℝ) :
    ∫ y in {y | nr y < ρ}, f (x₀ + y) = ∫ x in {x | nr (x - x₀) < ρ}, f x := by
  rw [← (measurePreserving_add_left volume x₀).setIntegral_preimage_emb
    (measurableEmbedding_addLeft x₀) f {x | nr (x - x₀) < ρ}]
  simp

private theorem uco_Res_shift (c : E d → E d) (ν : ℂ) (U : E d → ℂ) (x₀ y : E d) :
    Res (fun y => c (x₀ + y)) ν (fun y => U (x₀ + y)) y = Res c ν U (x₀ + y) := by
  have h : ∀ (V : E d → ℂ) i, pd i (fun y => V (x₀ + y)) = fun y => pd i V (x₀ + y) :=
    fun V i => by ext y; simp only [pd, fderiv_comp_add_left]
  simp only [Res, h]

private theorem uco_lim {U : ℕ → E d → ℂ} {u : E d → ℂ} {K S : Set (E d)} (hK : IsCompact K)
    (hU : ∀ j, Continuous (U j)) (hu : ContinuousOn u K) (h : TendstoUniformlyOn U u atTop K)
    (hS : MeasurableSet S) (hSK : S ⊆ K) :
    Tendsto (fun j => ∫ x in S, ‖U j x‖ ^ 2) atTop (𝓝 (∫ x in S, ‖u x‖ ^ 2)) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hu
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa using (measure_mono hSK).trans_lt hK.measure_lt_top⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (B + 1) ^ 2)
    (Eventually.of_forall fun j => ((hU j).norm.pow 2).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1 h 1 one_pos] with j hj
    refine (ae_restrict_iff' hS).2 (ae_of_all _ fun x hx => ?_)
    have h1 := hj x (hSK hx)
    have h2 := hB x (hSK hx)
    rw [dist_comm, dist_eq_norm] at h1
    have h3 := norm_le_norm_add_norm_sub' (U j x) (u x)
    rw [norm_pow, norm_norm]
    gcongr
    linarith
  · refine (ae_restrict_iff' hS).2 (ae_of_all _ fun x hx => ?_)
    exact ((h.tendsto_at (hSK hx)).norm).pow 2

/-- Decay of the weight between two radii. -/
private theorem uco_w_ratio {τ R : ℝ} (hτ : 0 ≤ τ) (hR : 0 < R) (hR1 : R ≤ 1 / 8) :
    uco_w d τ R ≤ Real.exp (-τ) * uco_w d τ (R / 2) := by
  have h2 : 0 < R / 2 := half_pos hR
  have hl : Real.log (R / 2) = Real.log R - Real.log 2 := Real.log_div hR.ne' two_ne_zero
  simp only [uco_w, Real.rpow_def_of_pos hR, Real.rpow_def_of_pos h2, ← Real.exp_add, hl]
  refine Real.exp_le_exp.2 ?_
  have h3 := Real.log_two_gt_d9
  have h4 : 0 ≤ Real.log 2 * d := by positivity
  have h5 := mul_le_mul_of_nonneg_left hR1 hτ
  have h6 : τ * 0.69 ≤ τ * Real.log 2 := by gcongr; linarith
  linarith

/-- The weighted mass of small balls around a flat point tends to zero. -/
private theorem uco_flat_lim {u : E d → ℂ} {x₀ : E d} (hf : Flat u x₀) {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun s => uco_w d τ s * ∫ x in {x | nr (x - x₀) < 4 * s}, ‖u x‖ ^ 2) (𝓝[>] 0)
      (𝓝 0) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * τ + d + 1)
  obtain ⟨C, r₀, hr₀, H⟩ := hf m
  have hlim : Tendsto (fun s : ℝ => Real.exp (2 * τ) * (|C| * 4 ^ m) * s) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_nonneg (uco_w_pos τ hs).le (integral_nonneg fun _ => sq_nonneg _)
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos),
      nhdsWithin_le_nhds (Iio_mem_nhds (show 0 < r₀ / 4 by positivity))] with s hs h1 h2
    have hs : 0 < s := hs
    have h1 : s < 1 := h1
    have h2 : s < r₀ / 4 := h2
    have h3 := H (4 * s) (by positivity) (by linarith)
    have h4 : s ^ (-2 * τ - d) * s ^ m ≤ s := by
      rw [← Real.rpow_natCast s m, ← Real.rpow_add hs]
      exact (Real.rpow_le_rpow_of_exponent_ge hs h1.le (by linarith)).trans_eq (Real.rpow_one s)
    have h5 : Real.exp (2 * τ * s) ≤ Real.exp (2 * τ) := Real.exp_le_exp.2 (by nlinarith)
    have h6 : 0 < s ^ (-2 * τ - d) := Real.rpow_pos_of_pos hs _
    calc _ ≤ uco_w d τ s * (|C| * (4 * s) ^ m) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) (uco_w_pos τ hs).le
          gcongr; exact le_abs_self C
      _ = Real.exp (2 * τ * s) * ((|C| * 4 ^ m) * (s ^ (-2 * τ - d) * s ^ m)) := by
          rw [uco_w, mul_pow]; ring
      _ ≤ Real.exp (2 * τ) * ((|C| * 4 ^ m) * s) := by gcongr
      _ = _ := by ring

private theorem flat_zero (hd : 0 < d) {c : E d → E d} (hc : ContDiffOn ℝ 1 c (orthant d)) {ν : ℂ}
    {u : E d → ℂ}
    (hu : ContinuousOn u (orthant d)) (hA : Appr c ν u) {a b : E d} (ha : ∀ i, 0 < a i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x₀ ∈ Icc a b, Flat u x₀ → ∀ x, nr (x - x₀) < ρ → u x = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min a
  set R := min (1 / 8) (a i₀ / 8)
  have hR : 0 < R := lt_min (by norm_num) (by linarith [ha i₀])
  have hR1 : R ≤ 1 / 8 := min_le_left _ _
  have hR2 : R ≤ a i₀ / 8 := min_le_right _ _
  set K : Set (E d) := Icc (fun i => a i / 2) fun i => b i + 1
  have hK : IsCompact K := isCompact_Icc
  have hKo : K ⊆ orthant d := fun x hx i => (half_pos (ha i)).trans_le (hx.1 i)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.continuousOn.mono hKo)
  obtain ⟨U, hU, hUu, hUr⟩ := hA (fun i => a i / 2) (fun i => b i + 1) fun i => half_pos (ha i)
  obtain ⟨C, τ₁, hC, hτ₁, H⟩ := uco_core hd M ν hR hR1
  refine ⟨R / 2, half_pos hR, fun x₀ hx₀ hf => ?_⟩
  have hin : ∀ y : E d, nr y < 4 * R → x₀ + y ∈ K := fun y hy => by
    have h1 := fun i => abs_le.1 (uco_abs_le y i)
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := hx₀.1 i
      have := hi₀ i
      have := (h1 i).1
      simp only [Pi.add_apply]; linarith
    · have := hx₀.2 i
      have := (h1 i).2
      simp only [Pi.add_apply]; linarith
  have hsub : ∀ ρ, ρ ≤ 4 * R → {x : E d | nr (x - x₀) < ρ} ⊆ K := fun ρ hρ x hx => by
    simpa using hin (x - x₀) (lt_of_lt_of_le hx hρ)
  set I : ℝ → ℝ := fun ρ => ∫ x in {x | nr (x - x₀) < ρ}, ‖u x‖ ^ 2
  have hI : ∀ ρ, 0 ≤ I ρ := fun ρ => integral_nonneg fun _ => sq_nonneg _
  have hIl : ∀ ρ, ρ ≤ 4 * R → Tendsto (fun j => ∫ y in {y | nr y < ρ}, ‖U j (x₀ + y)‖ ^ 2) atTop
      (𝓝 (I ρ)) := fun ρ hρ => by
    exact (uco_lim hK (fun j => (hU j).continuous) (hu.mono hKo) hUu
      (uco_open x₀ ρ).measurableSet (hsub ρ hρ)).congr fun j =>
        (uco_shift (fun x => ‖U j x‖ ^ 2) x₀ ρ).symm
  have stepA : ∀ τ, τ₁ ≤ τ → ∀ s, 0 < s → 4 * s ≤ R → uco_w d τ (R / 2) * I (R / 2) ≤
      C * (uco_w d τ R * I (4 * R) + uco_w d τ s * I (4 * s)) := by
    intro τ hτ s hs hsR
    have hδ : ∀ δ ∈ Ioi (0 : ℝ), uco_w d τ (R / 2) * I (R / 2) ≤
        C * (uco_w d τ R * (I (4 * R) + δ ^ 2) + uco_w d τ s * (I (4 * s) + δ ^ 2)) := by
      intro δ hδ
      refine le_of_tendsto_of_tendsto ((hIl (R / 2) (by linarith)).const_mul _)
        (((((hIl (4 * R) le_rfl).add_const (δ ^ 2)).const_mul _).add
          (((hIl (4 * s) (by linarith)).add_const (δ ^ 2)).const_mul _)).const_mul C) ?_
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hUr δ hδ] with j hj
      refine H τ hτ s hs hsR (fun y => U j (x₀ + y)) (fun y => c (x₀ + y)) δ
        ((hU j).comp (contDiff_const.add contDiff_id)) (fun y hy i => ?_) fun y hy => ?_
      · exact (norm_le_pi_norm (c (x₀ + y)) i).trans (hM _ (hin y hy))
      · rw [uco_Res_shift]
        simpa using (hj _ (hin y hy)).le
    refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun δ => C * (uco_w d τ R *
      (I (4 * R) + δ ^ 2) + uco_w d τ s * (I (4 * s) + δ ^ 2)))
      (Tendsto.mono_left ?_ nhdsWithin_le_nhds) (by
        filter_upwards [self_mem_nhdsWithin] with δ h using hδ δ h)
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have stepB : ∀ τ, τ₁ ≤ τ → I (R / 2) ≤ C * I (4 * R) * Real.exp (-τ) := by
    intro τ hτ
    have hτ0 : 0 ≤ τ := hτ₁.le.trans hτ
    have h1 : uco_w d τ (R / 2) * I (R / 2) ≤ C * (uco_w d τ R * I (4 * R) + 0) := by
      refine ge_of_tendsto (((uco_flat_lim hf hτ0).const_add _).const_mul C) ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (show 0 < R / 4 by positivity))] with s hs h2
      exact stepA τ hτ s hs (by linarith [show s < R / 4 from h2])
    have h2 := uco_w_pos (d := d) τ (half_pos hR)
    refine le_of_mul_le_mul_left (h1.trans ?_) h2
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (uco_w_ratio (d := d) hτ0 hR hR1) (hI (4 * R))) hC.le
    linarith
  have h0 : I (R / 2) = 0 := by
    refine le_antisymm (ge_of_tendsto (x := atTop) (f := fun τ => C * I (4 * R) * Real.exp (-τ))
      ?_ (by filter_upwards [eventually_ge_atTop τ₁] with τ h using stepB τ h)) (hI _)
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (C * I (4 * R))
  have hs2 := hsub (R / 2) (by linarith)
  have hcu : ContinuousOn u {x : E d | nr (x - x₀) < R / 2} := hu.mono (hs2.trans hKo)
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg ‖u x‖)
    (((hu.mono hKo).norm.pow 2).integrableOn_compact hK |>.mono_set hs2)).1 h0
  intro x hx
  have := Measure.eqOn_open_of_ae_eq hae (uco_open x₀ (R / 2)) (hcu.norm.pow 2)
    continuousOn_const hx
  simpa using this

private theorem ucp (hd : 0 < d) {c : E d → E d} (hc : ContDiffOn ℝ 1 c (orthant d)) {ν : ℂ}
    {u : E d → ℂ}
    (hu : ContinuousOn u (orthant d)) (hA : Appr c ν u)
    (hZ : 0 < volume {x | x ∈ orthant d ∧ u x = 0}) : ∀ x ∈ orthant d, u x = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have ho : IsOpen (orthant d) := by
    simp only [orthant, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hconv : Convex ℝ (orthant d) := fun x hx y hy s t hs ht hst i => by
    have h1 := hx i
    have h2 := hy i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hs.eq_or_lt with rfl | hs
    · obtain rfl : t = 1 := by linarith
      linarith
    · have := mul_pos hs h1
      have := mul_nonneg ht h2.le
      linarith
  have hbox : ∀ x ∈ orthant d, ∃ a b : E d, (∀ i, 0 < a i) ∧ Icc a b ∈ 𝓝 x := fun x hx => by
    refine ⟨fun i => x i / 2, fun i => x i + 1, fun i => half_pos (hx i), ?_⟩
    rw [← pi_univ_Icc]
    refine set_pi_mem_nhds finite_univ fun i _ => Icc_mem_nhds ?_ (by linarith)
    linarith [show 0 < x i from hx i]
  have hself : ∀ x : E d, ∀ ρ : ℝ, 0 < ρ → {y | nr (y - x) < ρ} ∈ 𝓝 x := fun x ρ hρ =>
    (uco_open x ρ).mem_nhds (by simpa [uco_nr_zero] using hρ)
  set A : Set (E d) := interior {x | u x = 0}
  have hflat : ∀ y ∈ A, Flat u y := fun y hy m => by
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
    refine ⟨0, r, hr, fun s _ hs => le_of_eq ?_⟩
    rw [zero_mul]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have h1 : x ∈ Metric.ball y r := by
      rw [mem_ball_iff_norm]; exact (uco_norm_le _).trans_lt (lt_of_lt_of_le hx hs)
    have h2 : u x = 0 := h h1
    simp [h2]
  obtain ⟨x₀, hx₀, hu₀, hf₀⟩ : ∃ x₀ ∈ orthant d, u x₀ = 0 ∧ Flat u x₀ := by
    by_contra! hn
    have h1 := (ae_restrict_iff' ho.measurableSet).1 (flat_ae hd hc hu hA)
    refine hZ.ne' (measure_mono_null (fun x hx => ?_) h1)
    exact fun h => hn x hx.1 hx.2 (h hx.1 hx.2)
  have hne : (orthant d ∩ A).Nonempty := by
    obtain ⟨a, b, ha, hab⟩ := hbox x₀ hx₀
    obtain ⟨ρ, hρ, H⟩ := flat_zero hd hc hu hA (b := b) ha
    exact ⟨x₀, hx₀, mem_interior_iff_mem_nhds.2 (mem_of_superset (hself x₀ ρ hρ) fun x hx =>
      H x₀ (mem_of_mem_nhds hab) hf₀ x hx)⟩
  have hcl : closure A ∩ orthant d ⊆ A := fun x hx => by
    obtain ⟨a, b, ha, hab⟩ := hbox x hx.2
    obtain ⟨ρ, hρ, H⟩ := flat_zero hd hc hu hA (b := b) ha
    have hs : {y : E d | nr (x - y) < ρ} ∈ 𝓝 x :=
      (isOpen_lt (uco_nr_cont.comp (continuous_const.sub continuous_id))
        continuous_const).mem_nhds (by simpa [uco_nr_zero] using hρ)
    obtain ⟨y, ⟨hy1, hy2⟩, hy⟩ := mem_closure_iff_nhds.1 hx.1 _ (inter_mem hab hs)
    exact mem_interior_iff_mem_nhds.2 (mem_of_superset ((uco_open y ρ).mem_nhds hy2) fun z hz =>
      H y hy1 (hflat y hy) z hz)
  exact fun x hx => interior_subset (hconv.isPreconnected.subset_of_closure_inter_subset
    isOpen_interior hne hcl hx)

end

section

/-! One dimensional change of variable. -/

variable {d : ℕ}

private theorem coo_cont {A : ℝ → ℝ} (h1 : ContDiffOn ℝ 2 A (Ici 0)) (h4 : ∀ s, 0 < s → 0 < A s) :
    ContinuousOn (fun u => (√(A u))⁻¹) (Ioi 0) :=
  ((h1.continuousOn.mono Ioi_subset_Ici_self).sqrt).inv₀
    fun s hs => (Real.sqrt_pos.2 (h4 s hs)).ne'

private theorem coo_int {A : ℝ → ℝ} (h1 : ContDiffOn ℝ 2 A (Ici 0)) (h2 : A 0 = 0)
    (h3 : 0 < derivWithin A (Ici 0) 0) (h4 : ∀ s, 0 < s → 0 < A s) {s : ℝ} (hs : 0 ≤ s) :
    IntervalIntegrable (fun u => (√(A u))⁻¹) volume 0 s := by
  have hc := coo_cont h1 h4
  have hd := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
    ((h1.differentiableOn (by norm_num) 0 self_mem_Ici).hasDerivWithinAt.mono Ioi_subset_Ici_self)
  obtain ⟨δ, hδ, hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (hd.eventually (lt_mem_nhds (half_lt_self h3)))
  set κ := derivWithin A (Ici 0) 0 / 2
  have hκ : 0 < κ := half_pos h3
  have hδ : 0 < δ := hδ
  have h0 : IntervalIntegrable (fun u => (√(A u))⁻¹) volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le]
    have hi : IntegrableOn (fun u : ℝ => (√κ)⁻¹ * u ^ (-(1 / 2) : ℝ)) (Ioc 0 δ) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).1
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).const_mul _
    refine hi.mono' ((hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu => ?_)
    have h5 : κ < slope A 0 u := hb hu
    rw [slope_def_field, h2, sub_zero, sub_zero, lt_div_iff₀ hu.1] at h5
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hu.1.le, ← Real.sqrt_eq_rpow,
      ← mul_inv, ← Real.sqrt_mul hκ.le]
    have := Real.sqrt_pos.2 (mul_pos hκ hu.1)
    gcongr
  rcases hs.eq_or_lt with rfl | hs
  · exact .refl
  refine h0.trans (ContinuousOn.intervalIntegrable (hc.mono fun u hu => ?_))
  exact (lt_min hδ hs).trans_le hu.1

private theorem coo_props {A : ℝ → ℝ} (h1 : ContDiffOn ℝ 2 A (Ici 0)) (h2 : A 0 = 0)
    (h3 : 0 < derivWithin A (Ici 0) 0) (h4 : ∀ s, 0 < s → 0 < A s)
    (h5 : (∫⁻ s in Ici (1 : ℝ), ENNReal.ofReal (√(A s))⁻¹) = ⊤) :
    (∀ s, 0 < s → HasDerivAt (psi A) (√(A s))⁻¹ s) ∧ ContinuousOn (psi A) (Ici 0) ∧
    StrictMonoOn (psi A) (Ici 0) ∧ BijOn (psi A) (Ioi 0) (Ioi 0) ∧
    Tendsto (psi A) atTop atTop := by
  have hc := coo_cont h1 h4
  have hD : ∀ s, 0 < s → HasDerivAt (psi A) (√(A s))⁻¹ s := fun s hs =>
    intervalIntegral.integral_hasDerivAt_right (coo_int h1 h2 h3 h4 hs.le)
      (hc.stronglyMeasurableAtFilter isOpen_Ioi _ hs) (hc.continuousAt (Ioi_mem_nhds hs))
  have hC : ContinuousOn (psi A) (Ici 0) := fun s hs => by
    have hs : 0 ≤ s := hs
    have h6 := intervalIntegral.continuousOn_primitive_interval'
      (coo_int h1 h2 h3 h4 (by linarith : 0 ≤ s + 1)) left_mem_uIcc
    rw [uIcc_of_le (by linarith)] at h6
    refine (h6 s ⟨hs, by linarith⟩).mono_of_mem_nhdsWithin ?_
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
  have hM : StrictMonoOn (psi A) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hC fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(hD s hs).deriv]
    exact inv_pos.2 (Real.sqrt_pos.2 (h4 s hs))
  have h0 : psi A 0 = 0 := by simp [psi]
  have hT : Tendsto (psi A) atTop atTop := by
    refine tendsto_atTop.2 fun y => ?_
    by_contra hn
    have hn : ∃ᶠ s in atTop, psi A s < y := by simpa [Filter.Frequently] using hn
    have hb : ∀ s, 1 ≤ s → psi A s ≤ y := fun s hs => by
      obtain ⟨u, hu, hu'⟩ := (hn.and_eventually (eventually_ge_atTop s)).exists
      exact (hM.monotoneOn (zero_le_one.trans hs) (by simp; linarith) hu').trans hu.le
    have hi : IntegrableOn (fun u => (√(A u))⁻¹) (Ioi 1) := by
      refine integrableOn_Ioi_of_intervalIntegral_norm_bounded y 1 (b := fun s : ℝ => max 1 s)
        (l := atTop) (fun s => ?_) (tendsto_atTop_mono (fun s => le_max_right 1 s) tendsto_id)
        (Eventually.of_forall fun s => ?_)
      · refine ((hc.mono fun u hu => ?_).integrableOn_Icc (a := 1)).mono_set Ioc_subset_Icc_self
        exact zero_lt_one.trans_le hu.1
      · have h7 := intervalIntegral.integral_add_adjacent_intervals
          (coo_int h1 h2 h3 h4 zero_le_one)
          ((coo_int h1 h2 h3 h4 zero_le_one).symm.trans
            (coo_int h1 h2 h3 h4 (zero_le_one.trans (le_max_left 1 s))))
        have h8 := hb _ (le_max_left 1 s)
        have h9 := hM.monotoneOn self_mem_Ici (by simp) (zero_le_one' ℝ)
        simp only [psi] at h8 h9
        rw [intervalIntegral.integral_same] at h9
        simp only [Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
        linarith
    have h7 := hi.lintegral_lt_top
    rw [← setLIntegral_congr Ioi_ae_eq_Ici.symm, h5] at h7
    exact lt_irrefl _ h7
  refine ⟨hD, hC, hM, ⟨fun s hs => ?_, (hM.mono Ioi_subset_Ici_self).injOn, fun y hy => ?_⟩, hT⟩
  · have := hM self_mem_Ici (le_of_lt hs) hs
    rwa [h0] at this
  · have hy : 0 < y := hy
    obtain ⟨T, h6, h7⟩ := ((hT.eventually_ge_atTop y).and (eventually_ge_atTop 0)).exists
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc h7 (hC.mono Icc_subset_Ici_self)
      (show y ∈ Icc _ _ from ⟨h0.trans_le hy.le, h6⟩)
    refine ⟨s, hs.1.lt_of_ne fun h => ?_, rfl⟩
    rw [← h, h0] at hy
    exact lt_irrefl _ hy

private theorem psi_props {d : ℕ} {a : Fin d → ℝ → ℝ} (h : DiffusionHypotheses d a) (i : Fin d) :
    (∀ s, 0 < s → HasDerivAt (psi (a i)) (√(a i s))⁻¹ s) ∧
    ContinuousOn (psi (a i)) (Ici 0) ∧ StrictMonoOn (psi (a i)) (Ici 0) ∧
    BijOn (psi (a i)) (Ioi 0) (Ioi 0) ∧ Tendsto (psi (a i)) atTop atTop ∧
    (∀ x, 0 < x → 0 < phi (a i) x ∧ psi (a i) (phi (a i) x) = x) ∧
    (∀ s, 0 < s → phi (a i) (psi (a i) s) = s) ∧
    (∀ x, 0 < x → HasDerivAt (phi (a i)) (√(a i (phi (a i) x))) x) := by
  obtain ⟨h1, h2, h3, h4, -, h5⟩ := h i
  obtain ⟨hD, hC, hM, hB, hT⟩ := coo_props h1 h2 h3 h4 h5
  have hr : ∀ x, 0 < x → 0 < phi (a i) x ∧ psi (a i) (phi (a i) x) = x := fun x hx =>
    ⟨Function.invFunOn_mem (hB.surjOn hx), Function.invFunOn_eq (hB.surjOn hx)⟩
  have hl : ∀ s, 0 < s → phi (a i) (psi (a i) s) = s := fun s hs =>
    hB.injOn.leftInvOn_invFunOn hs
  refine ⟨hD, hC, hM, hB, hT, hr, hl, fun x hx => ?_⟩
  have hm : StrictMonoOn (phi (a i)) (Ioi 0) := fun x hx y hy hxy => by
    rw [← hM.lt_iff_lt (hr x hx).1.le (hr y hy).1.le, (hr x hx).2, (hr y hy).2]
    exact hxy
  have hc : ContinuousAt (phi (a i)) x := by
    refine hm.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hx)
      (mem_of_superset (Ioi_mem_nhds (hr x hx).1) fun s hs => ?_)
    exact ⟨_, hB.mapsTo hs, hl s hs⟩
  have := HasDerivAt.of_local_left_inverse hc (hD _ (hr x hx).1)
    (inv_pos.2 (Real.sqrt_pos.2 (h4 _ (hr x hx).1))).ne'
    ((eventually_gt_nhds hx).mono fun y hy => (hr y hy).2)
  rwa [inv_inv] at this

end

section

/-! The change of variable on the orthant and the chain rule for the generator. -/

variable {d : ℕ}

private theorem coo_isOpen : IsOpen (orthant d) := by
  simp only [orthant, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

private theorem coo_succ {f g : ℝ → ℝ} {n : ℕ} (hf : ∀ s, 0 < s → HasDerivAt f (g s) s)
    (hg : ContDiffOn ℝ n g (Ioi 0)) : ContDiffOn ℝ (n + 1) f (Ioi 0) :=
  (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).2
    ⟨fun s hs => (hf s hs).differentiableAt.differentiableWithinAt, by simp,
      hg.congr fun s hs => (hf s hs).deriv⟩

private theorem coo_psi_smooth {a : Fin d → ℝ → ℝ} (h : DiffusionHypotheses d a) (i : Fin d) :
    ContDiffOn ℝ 2 (psi (a i)) (Ioi 0) ∧ ContDiffOn ℝ 2 (phi (a i)) (Ioi 0) := by
  have hp := psi_props h i
  have h1 : ContDiffOn ℝ 2 (a i) (Ioi 0) := (h i).1.mono Ioi_subset_Ici_self
  have h4 := (h i).2.2.2.1
  have hm : MapsTo (phi (a i)) (Ioi 0) (Ioi 0) := fun x hx => (hp.2.2.2.2.2.1 x hx).1
  have hD := hp.2.2.2.2.2.2.2
  have hs : ∀ n : ℕ, n ≤ 2 → ContDiffOn ℝ n (phi (a i)) (Ioi 0) →
      ContDiffOn ℝ (n + 1) (phi (a i)) (Ioi 0) := fun n hn hc =>
    coo_succ hD (((h1.of_le (by exact_mod_cast hn)).comp hc hm).sqrt
      fun x hx => (h4 _ (hm hx)).ne')
  refine ⟨?_, ?_⟩
  · refine coo_succ (n := 1) hp.1 (((h1.of_le (by norm_num)).sqrt fun s hs => (h4 s hs).ne').inv
      fun s hs => (Real.sqrt_pos.2 (h4 s hs)).ne')
  · refine hs 1 (by norm_num) (hs 0 (by norm_num) ?_)
    exact contDiffOn_zero.2 fun x hx => (hD x hx).continuousAt.continuousWithinAt

private theorem Psi_props {a : Fin d → ℝ → ℝ} (h : DiffusionHypotheses d a) :
    (∀ z ∈ orthant d, Psi a z ∈ orthant d ∧ Phi a (Psi a z) = z) ∧
    (∀ x ∈ orthant d, Phi a x ∈ orthant d ∧ Psi a (Phi a x) = x) ∧
    ContDiffOn ℝ 2 (Psi a) (orthant d) ∧ ContDiffOn ℝ 2 (Phi a) (orthant d) := by
  have hp := psi_props h
  refine ⟨fun z hz => ⟨fun i => (hp i).2.2.2.1.mapsTo (hz i),
      funext fun i => (hp i).2.2.2.2.2.2.1 _ (hz i)⟩,
    fun x hx => ⟨fun i => ((hp i).2.2.2.2.2.1 _ (hx i)).1,
      funext fun i => ((hp i).2.2.2.2.2.1 _ (hx i)).2⟩,
    contDiffOn_pi.2 fun i => ?_, contDiffOn_pi.2 fun i => ?_⟩
  · exact (coo_psi_smooth h i).1.comp (f := fun z : E d => z i) (by fun_prop) fun z hz => hz i
  · exact (coo_psi_smooth h i).2.comp (f := fun z : E d => z i) (by fun_prop) fun z hz => hz i

private theorem coo_pd_smooth {f : E d → ℝ} (hf : ContDiffOn ℝ 2 f (orthant d)) (i : Fin d) :
    ContDiffOn ℝ 1 (pd i f) (orthant d) :=
  (hf.fderiv_of_isOpen coo_isOpen (by norm_num)).clm_apply contDiffOn_const

private theorem coo_diff {f : E d → ℝ} {n : ℕ∞ω} (hf : ContDiffOn ℝ n f (orthant d)) (hn : n ≠ 0)
    {z : E d} (hz : z ∈ orthant d) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt (coo_isOpen.mem_nhds hz)).differentiableAt hn

private theorem coo_cd {f : E d → ℝ} (i : Fin d) {z : E d} (hz : z ∈ orthant d)
    (hf : DifferentiableAt ℝ f z) : coordinateDerivative d f i z = pd i f z := by
  rw [coordinateDerivative, lineDerivWithin_of_mem_nhds, hf.lineDeriv_eq_fderiv, pd]
  exact mem_of_superset (coo_isOpen.mem_nhds hz) fun y hy i => (hy i).le

/-- Inside the orthant the frozen derivatives are ordinary ones. -/
private theorem cd_eq {f : E d → ℝ} (hf : ContDiffOn ℝ 2 f (orthant d)) (i : Fin d) {z : E d}
    (hz : z ∈ orthant d) : coordinateDerivative d f i z = pd i f z ∧
      coordinateDerivative d (coordinateDerivative d f i) i z = pd i (pd i f) z := by
  have he : coordinateDerivative d f i =ᶠ[𝓝 z] pd i f :=
    (coo_isOpen.eventually_mem hz).mono fun y hy => coo_cd i hy (coo_diff hf (by norm_num) hy)
  refine ⟨he.self_of_nhds, ?_⟩
  rw [← coo_cd i hz (coo_diff (coo_pd_smooth hf i) one_ne_zero hz)]
  exact he.lineDerivWithin_eq_nhds

private theorem coo_pd_comp {a : Fin d → ℝ → ℝ} (h : DiffusionHypotheses d a) {f : E d → ℝ}
    (i : Fin d)
    {z : E d} (hz : z ∈ orthant d) (hf : DifferentiableAt ℝ f (Psi a z)) :
    pd i (fun y => f (Psi a y)) z = pd i f (Psi a z) * (√(a i (z i)))⁻¹ := by
  have hP : HasFDerivAt (Psi a) (ContinuousLinearMap.pi fun j =>
      (√(a j (z j)))⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) z :=
    hasFDerivAt_pi.2 fun j =>
      ((psi_props h j).1 _ (hz j)).comp_hasFDerivAt z (hasFDerivAt_apply j z)
  have he : (ContinuousLinearMap.pi fun j => (√(a j (z j)))⁻¹ •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) (Pi.single i 1) =
      (√(a i (z i)))⁻¹ • Pi.single i (1 : ℝ) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [pd, HasFDerivAt.fderiv (f := fun y => f (Psi a y)) (hf.hasFDerivAt.comp z hP),
    ContinuousLinearMap.comp_apply, he, map_smul,
    smul_eq_mul, mul_comm, pd]

/-- The chain rule for the generator. -/
private theorem gen_comp {a : Fin d → ℝ → ℝ} {b : E d → E d} (h : DiffusionHypotheses d a)
    {f : E d → ℝ} (hf : ContDiffOn ℝ 2 f (orthant d)) {z : E d} (hz : z ∈ orthant d) :
    gen a b (f ∘ Psi a) z = LL (drift a b) f (Psi a z) := by
  have hP := Psi_props h
  refine Finset.sum_congr rfl fun i _ => ?_
  have hA := (h i).2.2.2.1 _ (hz i)
  have hs := Real.sqrt_pos.2 hA
  have hq := Real.sq_sqrt hA.le
  have h1 : pd i (f ∘ Psi a) =ᶠ[𝓝 z] fun y => pd i f (Psi a y) * (√(a i (y i)))⁻¹ :=
    (coo_isOpen.eventually_mem hz).mono fun y hy =>
      coo_pd_comp h i hy (coo_diff hf (by norm_num) (hP.1 y hy).1)
  have hd1 : DifferentiableAt ℝ (pd i f) (Psi a z) :=
    coo_diff (coo_pd_smooth hf i) one_ne_zero (hP.1 z hz).1
  have hd2 : DifferentiableAt ℝ (fun y => pd i f (Psi a y)) z :=
    hd1.comp z ((hP.2.2.1.contDiffAt (coo_isOpen.mem_nhds hz)).differentiableAt (by norm_num))
  have hd3 : HasDerivAt (a i) (deriv (a i) (z i)) (z i) :=
    (((h i).1.contDiffAt (Ici_mem_nhds (hz i))).differentiableAt (by norm_num)).hasDerivAt
  have hd4 := ((hd3.sqrt hA.ne').inv hs.ne').comp_hasFDerivAt z
    (f := fun y : E d => y i) (hasFDerivAt_apply (𝕜 := ℝ) i z)
  have h2 : pd i (pd i (f ∘ Psi a)) z = pd i (pd i f) (Psi a z) * (√(a i (z i)))⁻¹ *
      (√(a i (z i)))⁻¹ - pd i f (Psi a z) *
        (deriv (a i) (z i) / (2 * √(a i (z i))) / √(a i (z i)) ^ 2) := by
    rw [← coo_pd_comp h i hz hd1, pd, h1.fderiv_eq,
      HasFDerivAt.fderiv (f := fun y => pd i f (Psi a y) * (√(a i (y i)))⁻¹)
        (hd2.hasFDerivAt.mul hd4)]
    simp [pd]
    ring
  simp only [h2, h1.self_of_nhds, drift, (hP.1 z hz).2]
  generalize √(a i (z i)) = s at *
  rw [← hq]
  field_simp
  ring

private theorem drift_smooth {a : Fin d → ℝ → ℝ} {b : E d → E d} (h : DiffusionHypotheses d a)
    (hb : DriftHypotheses d b) : ContDiffOn ℝ 1 (drift a b) (orthant d) := by
  have hP := Psi_props h
  have hF : ContDiffOn ℝ 1 (Phi a) (orthant d) := hP.2.2.2.of_le (by norm_num)
  have hm : MapsTo (Phi a) (orthant d) (orthant d) := fun x hx => (hP.2.1 x hx).1
  refine contDiffOn_pi.2 fun i => ?_
  have hFi : ContDiffOn ℝ 1 (fun x => Phi a x i) (orthant d) := contDiffOn_pi.1 hF i
  have hmi : MapsTo (fun x => Phi a x i) (orthant d) (Ioi 0) := fun x hx => hm hx i
  have h1 : ContDiffOn ℝ 2 (a i) (Ioi 0) := (h i).1.mono Ioi_subset_Ici_self
  have h2 : ContDiffOn ℝ 1 (deriv (a i)) (Ioi 0) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).1 h1).2.2
  have h3 : ∀ x ∈ orthant d, √(a i (Phi a x i)) ≠ 0 := fun x hx =>
    (Real.sqrt_pos.2 ((h i).2.2.2.1 _ (hmi hx))).ne'
  have h4 : ContDiffOn ℝ 1 (fun x => √(a i (Phi a x i))) (orthant d) :=
    ((h1.of_le (by norm_num)).comp hFi hmi).sqrt fun x hx => ((h i).2.2.2.1 _ (hmi hx)).ne'
  exact (((hb.1 i).comp hF fun x hx j => (hm hx j).le).div h4 h3).sub
    ((h2.comp hFi hmi).div (contDiffOn_const.mul h4) fun x hx => mul_ne_zero four_ne_zero (h3 x hx))

end

section

variable {d : ℕ}

private theorem exi_isOpen (d : ℕ) : IsOpen (orthant d) := by
  have : orthant d = ⋂ i, {z : Fin d → ℝ | 0 < z i} := by ext; simp [orthant]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

private theorem exi_eval (t : ℝ≥0) : Continuous fun w : Path d => w t := continuous_eval_const t

private theorem exi_surv (t : ℝ≥0) : MeasurableSet {w : Path d | w t ∈ orthant d} :=
  ((exi_isOpen d).preimage (exi_eval t)).measurableSet

private theorem exi_ie (t : ℝ≥0) : Measurable (interiorEvaluation d t) := by
  classical
  refine Measurable.subtype_mk (f := fun w : Path d => (interiorEvaluation d t w).1) ?_
  have : (fun w : Path d => (interiorEvaluation d t w).1) =
      fun w => if w t ∈ orthant d then w t else fun _ => 1 := by
    ext w; unfold interiorEvaluation; split_ifs <;> rfl
  rw [this]
  exact Measurable.ite (exi_surv t) (exi_eval t).measurable measurable_const

private theorem killed_eq_bind {a : Fin d → ℝ → ℝ} {b : E d → E d} (hH1 : DiffusionHypotheses d a)
    {P : orthant d → Measure (Path d)} (hPmeas : Measurable P)
    (_hmodel : ∀ x, IsAbsorbedDiffusionLaw d a b x (P x))
    (e : orthant d ≃ₜ orthant d) (he : ∀ z, (e z).1 = Psi a z.1)
    (ν : Measure (orthant d)) (t : ℝ≥0) :
    killedLaw d P ν t = ν.bind fun z => (pX (PP P a) t (e z)).map e.symm := by
  have hm : ∀ z, (pX (PP P a) t (e z)).map e.symm =
      ((P z).restrict {w | w t ∈ orthant d}).map (interiorEvaluation d t) := by
    intro z
    have h1 : Phi a (e z).1 = z.1 := by rw [he, ((Psi_props hH1).1 z.1 z.2).2]
    have h2 : PP P a t (e z).1 = (((P z).restrict {w | w t ∈ orthant d}).map
        (interiorEvaluation d t)).map (Subtype.val ∘ e) := by
      have h3 : Phi a (e z).1 ∈ orthant d ∧ (e z).1 ∈ orthant d := ⟨h1 ▸ z.2, (e z).2⟩
      have h4 : (⟨Phi a (e z).1, h3.1⟩ : orthant d) = z := Subtype.ext h1
      rw [PP, dite_eq_left h3, h4, Real.toNNReal_coe, Measure.map_map
        (measurable_subtype_coe.comp e.continuous.measurable) (exi_ie t)]
      refine Measure.map_congr ((ae_restrict_iff' (exi_surv t)).2 (ae_of_all _ fun w hw => ?_))
      have h5 : interiorEvaluation d t w = ⟨w t, hw⟩ := dite_eq_left hw
      simp only [Function.comp, h5, he]
    rw [pX, h2, ← Measure.map_map (f := e) measurable_subtype_coe e.continuous.measurable,
      (MeasurableEmbedding.subtype_coe (exi_isOpen d).measurableSet).comap_map,
      Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    simp
  simp_rw [hm]
  ext A hA
  have hi := exi_ie (d := d) t
  have hr : Measurable fun z => ((P z).restrict {w | w t ∈ orthant d}).map
      (interiorEvaluation d t) :=
    (Measure.measurable_map _ hi).comp (Measure.measurable_of_measurable_coe _ fun s hs => by
      simp_rw [Measure.restrict_apply hs]
      exact (Measure.measurable_coe (hs.inter (exi_surv t))).comp hPmeas)
  rw [killedLaw, Measure.map_apply hi hA, Measure.restrict_apply (hi hA),
    Measure.bind_apply ((hi hA).inter (exi_surv t)) hPmeas.aemeasurable,
    Measure.bind_apply hA hr.aemeasurable]
  refine lintegral_congr fun z => ?_
  rw [Measure.map_apply hi hA, Measure.restrict_apply (hi hA)]

private theorem exi_stay_open {O : Set (E d)} (hO : IsOpen O) :
    IsOpen {p : ℝ≥0 × Path d | p.2 ∈ stay O p.1} := by
  have h : {p : ℝ≥0 × Path d | p.2 ∈ stay O p.1} =
      {p | ∀ s ∈ Icc (0 : ℝ≥0) 1, p.2 (s * p.1) ∈ O} := by
    ext p
    refine ⟨fun h s hs => h _ (mul_le_of_le_one_left' hs.2), fun h r hr => ?_⟩
    rcases eq_or_ne p.1 0 with h0 | h0
    · have := h 0 (by simp)
      rwa [zero_mul, ← le_zero_iff.1 (h0 ▸ hr)] at this
    · have := h (r / p.1) ⟨zero_le, div_le_one_of_le₀ hr zero_le⟩
      rwa [div_mul_cancel₀ _ h0] at this
  rw [h, isOpen_iff_eventually]
  intro p hp
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
  have hc : Continuous fun z : (ℝ≥0 × Path d) × ℝ≥0 => z.1.2 (z.2 * z.1.1) := by fun_prop
  exact hc.continuousAt.eventually (hO.mem_nhds (hp s hs))

private theorem exi_stay_meas {O : Set (E d)} (hO : IsOpen O) (t : ℝ≥0) :
    MeasurableSet (stay O t) :=
  ((exi_stay_open hO).preimage (Continuous.prodMk_right t)).measurableSet

private theorem exi_meas (P : Measure (Path d)) [IsProbabilityMeasure P] {O : Set (E d)}
    (hO : IsOpen O) {G : E d → ℝ} (hG : ContinuousOn G O) :
    Measurable fun r : ℝ≥0 => ∫ w in stay O r, G (w r) ∂P := by
  have h1 : Measurable (O.indicator G) := by
    classical
    rw [← Set.piecewise_eq_indicator]
    exact hG.measurable_piecewise continuousOn_const hO.measurableSet
  have h2 : Measurable ({p : ℝ≥0 × Path d | p.2 ∈ stay O p.1}.indicator
      fun p => O.indicator G (p.2 p.1)) := by
    refine Measurable.indicator (h1.comp ?_) (exi_stay_open hO).measurableSet
    exact Continuous.measurable (by fun_prop)
  have h3 : (fun r : ℝ≥0 => ∫ w in stay O r, G (w r) ∂P) = fun r => ∫ w,
      ({p : ℝ≥0 × Path d | p.2 ∈ stay O p.1}.indicator fun p => O.indicator G (p.2 p.1))
        (r, w) ∂P := by
    ext r
    rw [← integral_indicator (exi_stay_meas hO r)]
    congr 1 with w
    by_cases hw : w ∈ stay O r
    · rw [indicator_of_mem hw, indicator_of_mem (s := {p : ℝ≥0 × Path d | p.2 ∈ stay O p.1}) hw,
        indicator_of_mem (hw r le_rfl)]
    · rw [indicator_of_notMem hw,
        indicator_of_notMem (s := {p : ℝ≥0 × Path d | p.2 ∈ stay O p.1}) hw]
  rw [h3]
  exact h2.stronglyMeasurable.integral_prod_right'.measurable

private theorem exi_int (P : Measure (Path d)) [IsProbabilityMeasure P] {O : Set (E d)}
    (hO : IsOpen O) {G : E d → ℝ} (hG : ContinuousOn G O) {B : ℝ} (hB : ∀ z ∈ O, |G z| ≤ B)
    (r : ℝ≥0) : IntegrableOn (fun w : Path d => G (w r)) (stay O r) P := by
  refine Integrable.of_bound ?_ B ?_
  · have h : MapsTo (fun w : Path d => w r) (stay O r) O := fun w hw => hw r le_rfl
    exact (hG.comp (exi_eval r).continuousOn h).aestronglyMeasurable (exi_stay_meas hO r)
  · exact (ae_restrict_iff' (exi_stay_meas hO r)).2 (ae_of_all _ fun w hw => hB _ (hw r le_rfl))

end

section

/-! Pathwise and measurability lemmas for Dynkin's inequality. -/

variable {d : ℕ}

/-- Staying in an open set up to time `r` is determined by the path up to time `r`. -/
private theorem dyn_stay_meas {m : MeasurableSpace (Path d)} {O : Set (E d)} (hO : IsOpen O)
    (r : ℝ≥0)
    (h : ∀ q ≤ r, @Measurable _ _ m _ fun w : Path d => w q) : MeasurableSet[m] (stay O r) := by
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense (Iic r)
  have key : stay O r = ⋃ n : ℕ, ⋂ q ∈ D,
      {w : Path d | w q.1 ∈ {y | ((n : ℝ≥0∞) + 1)⁻¹ ≤ Metric.infEDist y Oᶜ}} := by
    ext w
    simp only [stay, mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro hw
      have hK : IsCompact (w '' Iic r) := by
        rw [← Icc_bot]
        exact isCompact_Icc.image w.continuous
      obtain ⟨e, he, he'⟩ := Metric.exists_pos_forall_lt_edist hK hO.isClosed_compl
        (disjoint_compl_right_iff_subset.2 (image_subset_iff.2 fun q hq => hw q hq))
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_pos.2 he).ne'
      refine ⟨n, fun q _ => Metric.le_infEDist.2 fun y hy => ?_⟩
      exact ((ENNReal.inv_le_inv.2 le_self_add).trans hn.le).trans
        (he' _ (mem_image_of_mem w q.2) y hy).le
    · rintro ⟨n, hn⟩ q hq
      have hc : IsClosed {q : Iic r | ((n : ℝ≥0∞) + 1)⁻¹ ≤ Metric.infEDist (w q.1) Oᶜ} :=
        isClosed_le continuous_const
          (Metric.continuous_infEDist.comp (w.continuous.comp continuous_subtype_val))
      have h1 : (⟨q, hq⟩ : Iic r) ∈ closure D := hDd _
      have h2 := closure_minimal (fun q hq => hn q hq) hc h1
      by_contra h3
      have h4 : Metric.infEDist (w q) Oᶜ = 0 := Metric.infEDist_zero_of_mem h3
      simp [h4, ENNReal.add_eq_top] at h2
  rw [key]
  refine MeasurableSet.iUnion fun n => MeasurableSet.biInter hD fun q _ => h q.1 q.2 ?_
  exact (isClosed_le continuous_const Metric.continuous_infEDist).measurableSet

/-- Joint measurability of the staying event in time and path. -/
private theorem dyn_stay_joint {O : Set (E d)} (hO : IsOpen O) :
    MeasurableSet {z : ℝ × Path d | z.2 ∈ stay O z.1.toNNReal} := by
  have h : IsOpen {z : ℝ≥0 × Path d | z.2 ∈ stay O z.1} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨r, w⟩ hw
    have h1 : ∀ᶠ u in 𝓝 r, w u ∈ O := (hO.preimage w.continuous).mem_nhds (hw r le_rfl)
    obtain ⟨u, hu, hu'⟩ := exists_Icc_mem_subset_of_mem_nhdsGE (mem_nhdsWithin_of_mem_nhds h1)
    obtain ⟨v, hv, hv'⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hu'.1
    have h2 : MapsTo w (Icc 0 v) O := fun q hq => by
      rcases le_total q r with h | h
      · exact hw q h
      · exact hu'.2 (hv' ⟨h, hq.2⟩)
    filter_upwards [prod_mem_nhds (Iio_mem_nhds hv)
      (ContinuousMap.eventually_mapsTo isCompact_Icc hO h2)] with z hz q hq
    exact hz.2 ⟨zero_le, hq.trans hz.1.le⟩
  exact h.measurableSet.preimage (measurable_real_toNNReal.prodMap measurable_id)

/-- Stopped telescoping sums. -/
private theorem dyn_sum (h : ℝ → ℝ) (ρ : ℝ) (hρ : ρ ≤ 1) (N : ℕ) (hN : 0 < N) :
    (∑ k ∈ Finset.range N, if (k : ℝ) / N < ρ then h ((k + 1 : ℕ) / N) - h (k / N) else 0) =
      h (⌈ρ * N⌉₊ / N) - h 0 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 : (Finset.range N).filter (fun k : ℕ => (k : ℝ) / N < ρ) = Finset.range ⌈ρ * N⌉₊ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, div_lt_iff₀ hN', Nat.lt_ceil]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    exact_mod_cast h.trans_le (mul_le_of_le_one_left hN'.le hρ)
  rw [← Finset.sum_filter, h1, Finset.sum_range_sub (fun k : ℕ => h (k / N))]
  simp

/-- The exit time from an open set, truncated to `[s, t]`. -/
private theorem dyn_exit {O : Set (E d)} (hO : IsOpen O) (w : Path d) {s t : ℝ≥0} (hst : s ≤ t) :
    ∃ u : ℝ≥0, s ≤ u ∧ u ≤ t ∧ (∀ r, s ≤ r → r < t → (w ∈ stay O r ↔ r < u)) ∧
      (w ∈ stay O t ∧ u = t ∨ w ∉ stay O s ∧ u = s ∨
        w ∈ stay O s ∧ w ∉ stay O t ∧ w u ∈ frontier O) := by
  by_cases h1 : w ∈ stay O t
  · exact ⟨t, hst, le_rfl, fun r _ hr => ⟨fun _ => hr, fun _ q hq => h1 q (hq.trans hr.le)⟩,
      Or.inl ⟨h1, rfl⟩⟩
  by_cases h2 : w ∈ stay O s
  · set B : Set ℝ≥0 := {u | w u ∉ O} with hB
    have hBc : IsClosed B := (hO.preimage w.continuous).isClosed_compl
    obtain ⟨v, hv, hvB⟩ : ∃ v ≤ t, w v ∉ O := by simpa [stay] using h1
    have hm : sInf B ∈ B := hBc.csInf_mem ⟨v, hvB⟩ (OrderBot.bddBelow _)
    have hlt : ∀ r < sInf B, w r ∈ O := fun r hr => by
      by_contra h
      exact notMem_of_lt_csInf hr (OrderBot.bddBelow _) h
    have hs : s < sInf B := by
      by_contra h
      exact hm (h2 _ (not_lt.1 h))
    refine ⟨sInf B, hs.le, (csInf_le (OrderBot.bddBelow _) hvB).trans hv, fun r _ _ =>
      ⟨fun h => ?_, fun h q hq => hlt q (hq.trans_lt h)⟩, Or.inr (Or.inr ⟨h2, h1, ?_⟩)⟩
    · by_contra h'
      exact hm (h _ (not_lt.1 h'))
    · rw [hO.frontier_eq]
      refine ⟨?_, hm⟩
      have : (𝓝[<] sInf B).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hs⟩
      exact mem_closure_of_tendsto (w.continuous.continuousWithinAt (s := Iio (sInf B)))
        (eventually_mem_nhdsWithin.mono hlt)
  · exact ⟨s, le_rfl, hst, fun r hr _ => ⟨fun h => absurd (fun q hq => h q (hq.trans hr)) h2,
      fun h => absurd h hr.not_gt⟩, Or.inr (Or.inl ⟨h2, rfl⟩)⟩

end

section

/-! Compactly supported extensions and the generator. -/

variable {d : ℕ}

private theorem dyn_orth : IsOpen (orthant d) := by
  have : orthant d = Set.pi univ fun _ => Ioi 0 := by ext; simp [orthant]
  rw [this]
  exact isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi

/-- A function that is `C²` on the orthant agrees on a compact subset with a `C²` function
whose support is compact in the orthant. -/
private theorem dyn_ext {K : Set (E d)} (hK : IsCompact K) (hKo : K ⊆ orthant d) {f : E d → ℝ}
    (hf : ContDiffOn ℝ 2 f (orthant d)) : ∃ F : E d → ℝ, ContDiff ℝ 2 F ∧ HasCompactSupport F ∧
      tsupport F ⊆ orthant d ∧ ∀ y ∈ K, F y = f y := by
  obtain ⟨V, hV, hKV, hVo, hVc⟩ := exists_open_between_and_isCompact_closure hK dyn_orth hKo
  obtain ⟨χ, hχ, -, hχV, hχ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 2) hV hK.isClosed hKV
  have hsupp : tsupport (fun y => χ y * f y) ⊆ closure V := by
    rw [← hχV]
    exact closure_mono fun y hy => left_ne_zero_of_mul hy
  refine ⟨fun y => χ y * f y, contDiff_iff_contDiffAt.2 fun x => ?_,
    hVc.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans hVo, fun y hy => ?_⟩
  · by_cases hx : x ∈ orthant d
    · exact hχ.contDiffAt.mul (hf.contDiffAt (dyn_orth.mem_nhds hx))
    · have h := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hVo (hsupp h))
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h
  · simp [(hχ1 y).1 hy]

private theorem dyn_pd_congr {f g : E d → ℝ} {z : E d} (h : f =ᶠ[𝓝 z] g) (i : Fin d) :
    pd i f =ᶠ[𝓝 z] pd i g :=
  (h.fderiv (𝕜 := ℝ)).mono fun y hy => by simp only [pd, hy]

private theorem dyn_gen_congr {a : Fin d → ℝ → ℝ} {b : E d → E d} {f g : E d → ℝ} {z : E d}
    (h : f =ᶠ[𝓝 z] g) : gen a b f z = gen a b g z := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(dyn_pd_congr h i).eq_of_nhds, (dyn_pd_congr (dyn_pd_congr h i) i).eq_of_nhds]

private theorem dyn_gen_supp {a : Fin d → ℝ → ℝ} {b : E d → E d} {F : E d → ℝ} {z : E d}
    (h : z ∉ tsupport F) : gen a b F z = 0 := by
  rw [dyn_gen_congr (notMem_tsupport_iff_eventuallyEq.1 h)]
  have h0 : ∀ i : Fin d, pd i (0 : E d → ℝ) = 0 := fun i => by
    ext y
    simp [pd]
  simp [gen, h0]

private theorem dyn_gen_cont {a : Fin d → ℝ → ℝ} {b : E d → E d}
    (ha : ∀ i, ContinuousOn (a i) (Ioi 0))
    (hb : ContinuousOn b (orthant d)) {F : E d → ℝ} (hF : ContDiff ℝ 2 F)
    (hFo : tsupport F ⊆ orthant d) : Continuous (gen a b F) := by
  have hc : tsupport (gen a b F) ⊆ tsupport F :=
    closure_minimal (fun z hz => by_contra fun h => hz (dyn_gen_supp h)) (isClosed_tsupport _)
  refine continuous_of_tsupport fun x hx => ?_
  have hxo := hFo (hc hx)
  have h1 : ∀ i : Fin d, ContDiff ℝ 1 (pd i F) := fun i =>
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have h2 : ∀ i : Fin d, Continuous (pd i (pd i F)) := fun i =>
    ((h1 i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h3 := hb.continuousAt (dyn_orth.mem_nhds hxo)
  refine tendsto_finsetSum _ fun i _ => ?_
  have h4 : ContinuousAt (fun z : E d => a i (z i)) x :=
    ContinuousAt.comp (f := fun z : E d => z i) ((ha i).continuousAt (Ioi_mem_nhds (hxo i)))
      (continuous_apply i).continuousAt
  exact ((continuousAt_pi.1 h3 i).mul (h1 i).continuous.continuousAt).add
    ((h4.mul (h2 i).continuousAt).div_const 2)

private theorem dyn_abs_gen {a : Fin d → ℝ → ℝ} {b : E d → E d} {F : E d → ℝ} (hF : ContDiff ℝ 2 F)
    (hFo : tsupport F ⊆ orthant d) : absorbedGenerator d a b F = gen a b F := by
  ext z
  by_cases hz : z ∈ orthant d
  · rw [absorbedGenerator, indicator_of_mem hz]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(cd_eq hF.contDiffOn i hz).1, (cd_eq hF.contDiffOn i hz).2]
  · rw [absorbedGenerator, indicator_of_notMem hz, dyn_gen_supp fun h => hz (hFo h)]

end

section

/-! Dynkin's inequality. -/

variable {d : ℕ}

/-- The martingale of the martingale problem at a real time. -/
private def dynM (F G : E d → ℝ) (u : ℝ) (w : Path d) : ℝ :=
  F (w u.toNNReal) - F (w 0) - ∫ r in (0 : ℝ)..u, G (w r.toNNReal)

private theorem dynM_cont {F G : E d → ℝ} (hF : Continuous F) (hG : Continuous G) (w : Path d) :
    Continuous fun u => dynM F G u w := by
  have hw : Continuous fun r : ℝ => w r.toNNReal := w.continuous.comp continuous_real_toNNReal
  exact ((hF.comp hw).sub continuous_const).sub
    (intervalIntegral.continuous_primitive (fun _ _ => (hG.comp hw).intervalIntegrable _ _) 0)

private theorem dynM_sub {F G : E d → ℝ} (hG : Continuous G) (w : Path d) (s u : ℝ) :
    dynM F G u w - dynM F G s w =
      F (w u.toNNReal) - F (w s.toNNReal) - ∫ r in s..u, G (w r.toNNReal) := by
  have hw : Continuous fun r : ℝ => G (w r.toNNReal) :=
    hG.comp (w.continuous.comp continuous_real_toNNReal)
  rw [← intervalIntegral.integral_interval_sub_left (hw.intervalIntegrable 0 u)
    (hw.intervalIntegrable 0 s)]
  simp only [dynM]
  ring

private theorem dynM_bound {F G : E d → ℝ} {A B : ℝ} (hF : ∀ y, |F y| ≤ A) (hG : ∀ y, |G y| ≤ B)
    (w : Path d) {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) : |dynM F G u w| ≤ A + A + B * t := by
  have h1 : ‖∫ r in (0 : ℝ)..u, G (w r.toNNReal)‖ ≤ B * |u - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => hG _
  have h2 : B * |u - 0| ≤ B * t := by
    rw [sub_zero, abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left hut ((abs_nonneg _).trans (hG 0))
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hF _) (hF _))) ?_)
  exact h1.trans h2

/-- Optional stopping at the exit time from `O`, truncated to `[s, t]`. -/
private theorem dyn_stop {F G : E d → ℝ} (hF : Continuous F) (hG : Continuous G) {A B : ℝ}
    (hFA : ∀ y, |F y| ≤ A) (hGB : ∀ y, |G y| ≤ B) {P : Measure (Path d)}
    [IsProbabilityMeasure P] {Φ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Path d))}
    (had : Adapted Φ (fun t w => w t)) (hM : Martingale (fun t : ℝ≥0 => dynM F G t) Φ P)
    {O : Set (E d)} (hO : IsOpen O) {s t : ℝ≥0} (hst : s < t) {u : Path d → ℝ≥0}
    (hu : ∀ w, s ≤ u w ∧ u w ≤ t ∧ ∀ r, s ≤ r → r < t → (w ∈ stay O r ↔ r < u w)) :
    Integrable (fun w => dynM F G (u w) w - dynM F G s w) P ∧
      ∫ w, (dynM F G (u w) w - dynM F G s w) ∂P = 0 := by
  have hst' : (0 : ℝ) < t - s := sub_pos.2 (NNReal.coe_lt_coe.2 hst)
  set T : ℕ → ℕ → ℝ≥0 := fun N k => s + (k / N : ℝ≥0) * (t - s) with hT
  have hTc : ∀ N k, (T N k : ℝ) = s + (k / N : ℝ) * (t - s) := fun N k => by
    simp [hT, NNReal.coe_sub hst.le]
  set S : ℕ → Path d → ℝ := fun N w => ∑ k ∈ Finset.range N,
    (stay O (T N k)).indicator (fun w => dynM F G (T N (k + 1)) w - dynM F G (T N k) w) w with hS
  set ρ : Path d → ℝ := fun w => (u w - s) / (t - s) with hρ
  have hρ0 : ∀ w, 0 ≤ ρ w := fun w =>
    div_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 (hu w).1)) hst'.le
  have hρ1 : ∀ w, ρ w ≤ 1 := fun w =>
    div_le_one_of_le₀ (sub_le_sub_right (NNReal.coe_le_coe.2 (hu w).2.1) _) hst'.le
  have hint : ∀ N k, Integrable (fun w => dynM F G (T N (k + 1)) w - dynM F G (T N k) w) P :=
    fun N k => (hM.integrable _).sub (hM.integrable _)
  have hms : ∀ r, MeasurableSet[Φ r] (stay O r) := fun r =>
    dyn_stay_meas hO r fun q hq => (had q).mono (Φ.mono hq) le_rfl
  have hSi : ∀ N, Integrable (S N) P := fun N =>
    integrable_finsetSum _ fun k _ => (hint N k).indicator (Φ.le _ _ (hms _))
  have hS0 : ∀ N, ∫ w, S N w ∂P = 0 := fun N => by
    rw [integral_finsetSum _ fun k _ => (hint N k).indicator (Φ.le _ _ (hms _))]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [integral_indicator (Φ.le _ _ (hms _)), integral_sub (hM.integrable _).integrableOn
      (hM.integrable _).integrableOn, sub_eq_zero]
    refine (hM.setIntegral_eq ?_ (hms _)).symm
    simp only [hT]
    gcongr
    simp
  have hSe : ∀ N, 0 < N → ∀ w, S N w =
      dynM F G (s + (⌈ρ w * N⌉₊ / N : ℝ) * (t - s)) w - dynM F G s w := fun N hN w => by
    have h := dyn_sum (fun v => dynM F G (s + v * (t - s)) w) (ρ w) (hρ1 w) N hN
    simp only [zero_mul, add_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : (k : ℝ) / N < 1 :=
      (div_lt_one (Nat.cast_pos.2 hN)).2 (Nat.cast_lt.2 (Finset.mem_range.1 hk))
    have h1 : w ∈ stay O (T N k) ↔ (k : ℝ) / N < ρ w := by
      rw [(hu w).2.2 _ le_self_add, ← NNReal.coe_lt_coe, hTc, hρ, lt_div_iff₀ hst',
        lt_sub_iff_add_lt']
      rw [← NNReal.coe_lt_coe, hTc]
      nlinarith
    by_cases hm : (k : ℝ) / N < ρ w
    · rw [ite_eq_left hm, indicator_of_mem (h1.2 hm), hTc, hTc]
    · rw [ite_eq_right hm, indicator_of_notMem (mt h1.1 hm)]
  have hlim : ∀ w, Tendsto (fun N => S N w) atTop (𝓝 (dynM F G (u w) w - dynM F G s w)) :=
    fun w => by
      have h1 : Tendsto (fun N : ℕ => (⌈ρ w * N⌉₊ : ℝ) / N) atTop (𝓝 (ρ w)) :=
        (tendsto_nat_ceil_mul_div_atTop (hρ0 w)).comp tendsto_natCast_atTop_atTop
      have h2 : Continuous fun v : ℝ => dynM F G (s + v * (t - s)) w :=
        (dynM_cont hF hG w).comp (by fun_prop)
      have h3 : (s : ℝ) + ρ w * (t - s) = u w := by
        rw [hρ, div_mul_cancel₀ _ hst'.ne']
        ring
      have h4 := ((h2.tendsto (ρ w)).comp h1).sub_const (dynM F G s w)
      rw [h3] at h4
      refine h4.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN using (hSe N hN w).symm
  have hbd : ∀ v : ℝ, 0 ≤ v → v ≤ t → ∀ w, ‖dynM F G v w - dynM F G s w‖ ≤
      (A + A + B * t) + (A + A + B * t) := fun v h0 h1 w =>
    (abs_sub _ _).trans (add_le_add (dynM_bound hFA hGB w h0 h1)
      (dynM_bound hFA hGB w s.2 (NNReal.coe_le_coe.2 hst.le)))
  have hSb : ∀ᶠ N in atTop, ∀ᵐ w ∂P, ‖S N w‖ ≤ (A + A + B * t) + (A + A + B * t) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    refine ae_of_all _ fun w => ?_
    rw [hSe N hN w]
    have h1 : (⌈ρ w * N⌉₊ / N : ℝ) ≤ 1 := by
      refine div_le_one_of_le₀ (Nat.cast_le.2 (Nat.ceil_le.2 ?_)) (Nat.cast_nonneg _)
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) (hρ1 w)
    refine hbd _ (by positivity) ?_ w
    nlinarith
  refine ⟨Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
    (fun N => (hSi N).aestronglyMeasurable) (ae_of_all _ hlim)) _
    (ae_of_all _ fun w => hbd _ (u w).2 (NNReal.coe_le_coe.2 (hu w).2.1) w), ?_⟩
  have h := tendsto_integral_filter_of_dominated_convergence (μ := P)
    (fun _ => (A + A + B * t) + (A + A + B * t))
    (Eventually.of_forall fun N => (hSi N).aestronglyMeasurable) hSb (integrable_const _)
    (ae_of_all _ hlim)
  simp only [hS0] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- Dynkin's inequality for the process stopped on leaving an open set. -/
private theorem dynkin_le {a : Fin d → ℝ → ℝ} {b : E d → E d} (ha : ∀ i, ContinuousOn (a i) (Ioi 0))
    (hb : ContinuousOn b (orthant d)) {x : orthant d} {P : Measure (Path d)}
    (hP : IsAbsorbedDiffusionLaw d a b x P) {O : Set (E d)} (hO : IsOpen O)
    (hO1 : closure O ⊆ orthant d) (hO2 : Bornology.IsBounded O) {f : E d → ℝ}
    (hf : ContDiffOn ℝ 2 f (orthant d)) (h0 : ∀ y ∈ frontier O, 0 ≤ f y) {s t : ℝ≥0}
    (hst : s ≤ t) :
    ∫ w in stay O t, f (w t) ∂P ≤ (∫ w in stay O s, f (w s) ∂P) +
      ∫ r in (s : ℝ)..t, ∫ w in stay O r.toNNReal, gen a b f (w r.toNNReal) ∂P := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨hprob, -, Φ, had, hmart⟩ := hP
  obtain ⟨F, hF, hFc, hFo, hFf⟩ := dyn_ext hO2.isCompact_closure hO1 hf
  have hG := dyn_gen_cont ha hb hF hFo
  have hGf : ∀ y ∈ O, gen a b f y = gen a b F y := fun y hy => dyn_gen_congr <| by
    filter_upwards [hO.mem_nhds hy] with z hz using (hFf z (subset_closure hz)).symm
  obtain ⟨A, hA⟩ := hF.continuous.bounded_above_of_compact_support hFc
  obtain ⟨B, hB⟩ := hG.bounded_above_of_compact_support
    (hFc.mono' fun z hz => by_contra fun h => hz (dyn_gen_supp h))
  have hM : Martingale (fun t : ℝ≥0 => dynM F (gen a b F) t) Φ P := by
    have h := hmart F hF hFc
    rw [dyn_abs_gen hF hFo] at h
    refine (congrArg (Martingale · Φ P) ?_).mpr h
    ext t w
    simp only [dynM, Real.toNNReal_coe]
  choose u hu1 hu2 hu3 hu4 using fun w : Path d => dyn_exit hO w hst
  obtain ⟨hLi, hL0⟩ := dyn_stop hF.continuous hG hA hB had hM hO hlt
    fun w => ⟨hu1 w, hu2 w, hu3 w⟩
  set Γ : ℝ → Path d → ℝ := fun r => (stay O r.toNNReal).indicator
    fun w => gen a b F (w r.toNNReal) with hΓ
  have hms : ∀ r, MeasurableSet (stay O r) := fun r =>
    dyn_stay_meas hO r fun q _ => ContinuousMap.measurable_eval q
  have hΓi : Integrable (Function.uncurry Γ) ((volume.restrict (uIoc (s : ℝ) t)).prod P) := by
    rw [uIoc_of_le (NNReal.coe_le_coe.2 hst)]
    have h1 : Measurable fun z : ℝ × Path d => gen a b F (z.2 z.1.toNNReal) := by
      have h2 : Continuous fun z : ℝ × Path d => gen a b F (z.2 z.1.toNNReal) := hG.comp
        (continuous_snd.eval (continuous_real_toNNReal.comp continuous_fst))
      exact h2.measurable
    have h2 : Function.uncurry Γ = {z : ℝ × Path d | z.2 ∈ stay O z.1.toNNReal}.indicator
        fun z => gen a b F (z.2 z.1.toNNReal) := rfl
    rw [h2]
    refine (Integrable.of_bound h1.aestronglyMeasurable B
      (ae_of_all _ fun z => hB _)).indicator (dyn_stay_joint hO)
  have hswap : ∫ r in (s : ℝ)..t, ∫ w in stay O r.toNNReal, gen a b f (w r.toNNReal) ∂P =
      ∫ w, (∫ r in (s : ℝ)..t, Γ r w) ∂P := by
    rw [← intervalIntegral_integral_swap hΓi]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [hΓ]
    rw [integral_indicator (hms _)]
    exact setIntegral_congr_fun (hms _) fun w hw => hGf _ (hw _ le_rfl)
  have hΓI : Integrable (fun w => ∫ r in (s : ℝ)..t, Γ r w) P := by
    have h := hΓi.integral_prod_right
    rw [uIoc_of_le (NNReal.coe_le_coe.2 hst)] at h
    simp only [intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hst)]
    exact h
  have hpath : ∀ w, ∫ r in (s : ℝ)..t, Γ r w = ∫ r in (s : ℝ)..u w, gen a b F (w r.toNNReal) := by
    intro w
    have h1 : ∀ r ∈ Ioo (s : ℝ) t, Γ r w =
        (Iio (u w : ℝ)).indicator (fun r => gen a b F (w r.toNNReal)) r := fun r hr => by
      have hr0 : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r (s.2.trans hr.1.le)
      have h2 := hu3 w r.toNNReal (by rw [← NNReal.coe_le_coe, hr0]; exact hr.1.le)
        (by rw [← NNReal.coe_lt_coe, hr0]; exact hr.2)
      rw [← NNReal.coe_lt_coe, hr0] at h2
      by_cases h : r < u w
      · simp only [hΓ, indicator_of_mem (h2.2 h), indicator_of_mem (mem_Iio.2 h)]
      · simp only [hΓ, indicator_of_notMem (mt h2.1 h), indicator_of_notMem (mt mem_Iio.1 h)]
    rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hst),
      intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 (hu1 w)), integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo h1,
      setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio,
      min_eq_right (NNReal.coe_le_coe.2 (hu2 w))]
  have hfi : ∀ r, Integrable ((stay O r).indicator fun w => F (w r)) P := fun r =>
    (Integrable.of_bound (hF.continuous.measurable.comp
      (ContinuousMap.measurable_eval r)).aestronglyMeasurable A
      (ae_of_all _ fun w => hA _)).indicator (hms r)
  have hfe : ∀ r, ∫ w in stay O r, f (w r) ∂P = ∫ w, (stay O r).indicator (fun w => F (w r)) w ∂P :=
    fun r => by
      rw [integral_indicator (hms r)]
      exact setIntegral_congr_fun (hms r) fun w hw => (hFf _ (subset_closure (hw r le_rfl))).symm
  have hle : ∀ w, (stay O t).indicator (fun w => F (w t)) w - (stay O s).indicator
      (fun w => F (w s)) w - ∫ r in (s : ℝ)..t, Γ r w ≤
      dynM F (gen a b F) (u w) w - dynM F (gen a b F) s w := fun w => by
    rw [dynM_sub hG, hpath w, Real.toNNReal_coe, Real.toNNReal_coe]
    refine sub_le_sub_right ?_ _
    rcases hu4 w with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · rw [indicator_of_mem h1, h2, indicator_of_mem fun q hq => h1 q (hq.trans hst)]
    · rw [indicator_of_notMem h1, h2,
        indicator_of_notMem fun h : w ∈ stay O t => h1 fun q hq => h q (hq.trans hst)]
      simp
    · rw [indicator_of_mem h1, indicator_of_notMem h2]
      exact sub_le_sub_right ((h0 _ h3).trans_eq (hFf _ h3.1).symm) _
  have h := integral_mono (((hfi t).sub (hfi s)).sub hΓI) hLi hle
  have h1 := integral_sub ((hfi t).sub (hfi s)) hΓI
  have h2 := integral_sub (hfi t) (hfi s)
  simp only [Pi.sub_apply] at h h1 h2
  rw [hfe, hfe, hswap]
  linarith

end

section

variable {d : ℕ}

private theorem exi_pd_cont {f : E d → ℝ} {n m : ℕ} (hf : ContDiffOn ℝ n f (orthant d))
    (h : m + 1 ≤ n)
    (i : Fin d) : ContDiffOn ℝ m (pd i f) (orthant d) :=
  (hf.fderiv_of_isOpen (exi_isOpen d) (by exact_mod_cast h)).clm_apply contDiffOn_const

private theorem exi_gen_cont {a : Fin d → ℝ → ℝ} {b : E d → E d}
    (ha : ∀ i, ContinuousOn (a i) (Ioi 0))
    (hb : ContinuousOn b (orthant d)) {f : E d → ℝ} (hf : ContDiffOn ℝ 2 f (orthant d)) :
    ContinuousOn (gen a b f) (orthant d) := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  have h1 := exi_pd_cont (n := 2) (m := 1) hf (by norm_num) i
  have h2 := exi_pd_cont (n := 1) (m := 0) h1 (by norm_num) i
  have h3 : MapsTo (fun z : E d => z i) (orthant d) (Ioi 0) := fun z hz => hz i
  exact (((continuous_apply i).comp_continuousOn hb).mul h1.continuousOn).add
    ((((ha i).comp (continuous_apply i).continuousOn h3).mul h2.continuousOn).div_const 2)

/-- Geometric decay of the probability of staying in a bounded set with a Lyapunov function. -/
private theorem exi_decay {a : Fin d → ℝ → ℝ} {b : E d → E d} (ha : ∀ i, ContinuousOn (a i) (Ioi 0))
    (hb : ContinuousOn b (orthant d)) {x : orthant d} {P : Measure (Path d)}
    (hP : IsAbsorbedDiffusionLaw d a b x P) {O : Set (E d)} (hO : IsOpen O)
    (hO1 : closure O ⊆ orthant d) (hO2 : Bornology.IsBounded O) {W : E d → ℝ}
    (hW : ContDiffOn ℝ 2 W (orthant d)) (h1 : ∀ y ∈ closure O, 1 ≤ W y) (h2 : ∀ y ∈ O, W y ≤ 2)
    {q : ℝ} (hq : 1 ≤ q) (hg : ∀ y ∈ O, gen a b W y ≤ -(2 * q)) (n : ℕ) :
    P.real (stay O n) ≤ 2 * (q⁻¹) ^ n := by
  have := hP.1
  have hGc := exi_gen_cont ha hb hW
  obtain ⟨B, hB⟩ := (Metric.isCompact_of_isClosed_isBounded isClosed_closure
    hO2.closure).exists_bound_of_continuousOn (hGc.mono hO1)
  have hGi := exi_int P hO (hGc.mono (subset_closure.trans hO1)) fun z hz =>
    hB z (subset_closure hz)
  have hWi := exi_int P hO (hW.continuousOn.mono (subset_closure.trans hO1)) (B := 2) fun z hz =>
    abs_le.2 ⟨by linarith [h1 z (subset_closure hz)], h2 z hz⟩
  have hm := fun t => exi_stay_meas hO t
  have hlo : ∀ t, P.real (stay O t) ≤ ∫ w in stay O t, W (w t) ∂P := fun t => by
    have := setIntegral_mono_on (integrableOn_const (measure_ne_top P _)) (hWi t) (hm t)
      (f := fun _ => (1 : ℝ)) fun w hw => h1 _ (subset_closure (hw t le_rfl))
    simpa using this
  have hup : ∀ t, ∫ w in stay O t, W (w t) ∂P ≤ 2 * P.real (stay O t) := fun t => by
    have := setIntegral_mono_on (hWi t) (integrableOn_const (measure_ne_top P _)) (hm t)
      (g := fun _ => (2 : ℝ)) fun w hw => h2 _ (hw t le_rfl)
    simpa [mul_comm] using this
  refine (hlo n).trans ?_
  induction n with
  | zero =>
    have := hup 0
    have h3 : P.real (stay O 0) ≤ 1 := measureReal_le_one
    simp only [Nat.cast_zero, pow_zero, mul_one]
    linarith
  | succ n ih =>
    have hq0 : 0 < q := by linarith
    have hd := dynkin_le ha hb hP hO hO1 hO2 hW (fun y hy => zero_le_one.trans
      (h1 y (frontier_subset_closure hy))) (s := n) (t := (n + 1 : ℕ)) (by simp)
    set F : ℝ → ℝ := fun r => ∫ w in stay O r.toNNReal, gen a b W (w r.toNNReal) ∂P
    have hF : ∀ r, ‖F r‖ ≤ |B| := fun r => by
      have h (w) (hw : w ∈ stay O r.toNNReal) : ‖gen a b W (w r.toNNReal)‖ ≤ |B| :=
        (hB _ (subset_closure (hw _ le_rfl))).trans (le_abs_self B)
      refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top P _) h).trans ?_
      exact mul_le_of_le_one_right (abs_nonneg B) measureReal_le_one
    have hFm : Measurable F := (exi_meas P hO (hGc.mono (subset_closure.trans hO1))).comp
      measurable_real_toNNReal
    have hFi : IntervalIntegrable F volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
      (intervalIntegrable_const (c := |B|)).mono_fun hFm.aestronglyMeasurable
        (ae_of_all _ fun r => (hF r).trans (le_abs_self _))
    have h4 : ∫ r in (n : ℝ)..((n + 1 : ℕ) : ℝ), F r ≤
        ∫ r in (n : ℝ)..((n + 1 : ℕ) : ℝ), -(2 * q) * P.real (stay O (n + 1 : ℕ)) := by
      refine intervalIntegral.integral_mono_on (by simp) hFi (by simp) fun r hr => ?_
      have h5 := setIntegral_mono_on (hGi r.toNNReal) (integrableOn_const (measure_ne_top P _))
        (hm r.toNNReal) (g := fun _ => -(2 * q)) fun w hw => hg _ (hw _ le_rfl)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h5
      refine h5.trans (mul_le_mul_of_nonpos_left (measureReal_mono fun w hw s hs => hw s
        (hs.trans ?_)) (by linarith))
      exact Real.toNNReal_le_iff_le_coe.2 (by exact_mod_cast hr.2)
    have h6 := hup (n + 1 : ℕ)
    rw [intervalIntegral.integral_const] at h4
    simp only [NNReal.coe_natCast] at hd
    have h7 : (∫ w in stay O (n + 1 : ℕ), W (w (n + 1 : ℕ)) ∂P) * q ≤ 2 * q⁻¹ ^ n := by
      push_cast at *
      simp only [add_sub_cancel_left, one_smul] at h4
      have h8 := mul_le_mul_of_nonneg_left h6 hq0.le
      have h9 := (measureReal_nonneg (μ := P)).trans (hlo (n + 1))
      linarith
    rw [pow_succ, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hq0]
    exact h7

end

section

variable {d : ℕ}

private theorem exi_pd_rpow {V : E d → ℝ} {z : E d} (hV : DifferentiableAt ℝ V z) (h0 : 0 < V z)
    (p : ℝ)
    (i : Fin d) : pd i (fun y => V y ^ p) z = p * V z ^ (p - 1) * pd i V z := by
  rw [pd, (hV.hasFDerivAt.rpow_const (Or.inl h0.ne')).fderiv]
  simp [pd]

/-- The generator on `2 - V ^ (-β)`. -/
private theorem exi_gen {a : Fin d → ℝ → ℝ} {b : E d → E d} {V : E d → ℝ}
    (hV : ContDiffOn ℝ 2 V (orthant d)) (h0 : ∀ z ∈ orthant d, 0 < V z) {β : ℝ} (hβ : 0 < β)
    {z : E d} (hz : z ∈ orthant d) (ha : ∀ i, 0 ≤ a i (z i)) :
    gen a b (fun y => 2 - V y ^ (-β)) z ≤ β * V z ^ (-β - 1) * gen a b V z := by
  have hn := (exi_isOpen d).mem_nhds hz
  have hd : ∀ y ∈ orthant d, DifferentiableAt ℝ V y := fun y hy =>
    (hV.contDiffAt ((exi_isOpen d).mem_nhds hy)).differentiableAt (by norm_num)
  have h1 : ∀ i, ∀ y ∈ orthant d, pd i (fun y => 2 - V y ^ (-β)) y =
      β * (V y ^ (-β - 1) * pd i V y) := fun i y hy => by
    have := exi_pd_rpow (hd y hy) (h0 y hy) (-β) i
    rw [pd] at this ⊢
    rw [fderiv_const_sub, neg_apply, this]
    ring
  have h2 : ∀ i, pd i (pd i fun y => 2 - V y ^ (-β)) z =
      β * (V z ^ (-β - 1) * pd i (pd i V) z -
        (β + 1) * V z ^ (-β - 1 - 1) * (pd i V z) ^ 2) := fun i => by
    have h3 : pd i (fun y => 2 - V y ^ (-β)) =ᶠ[𝓝 z] fun y => β * (V y ^ (-β - 1) * pd i V y) :=
      eventually_of_mem hn (h1 i)
    have h4 : DifferentiableAt ℝ (pd i V) z :=
      ((exi_pd_cont (n := 2) (m := 1) hV (by norm_num) i).contDiffAt hn).differentiableAt
        (by norm_num)
    have h5 := exi_pd_rpow (hd z hz) (h0 z hz) (-β - 1) i
    have h6 : DifferentiableAt ℝ (fun y => V y ^ (-β - 1)) z :=
      (hd z hz).rpow_const (Or.inl (h0 z hz).ne')
    rw [pd] at h5
    rw [pd, h3.fderiv_eq, fderiv_const_mul (h6.fun_mul h4), fderiv_fun_mul h6 h4]
    simp only [smul_apply, add_apply, h5, smul_eq_mul]
    simp only [pd]
    ring
  rw [gen, gen, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [h1 i z hz, h2 i]
  have h7 : 0 ≤ a i (z i) * (β * ((β + 1) * V z ^ (-β - 1 - 1) * (pd i V z) ^ 2)) :=
    mul_nonneg (ha i) (mul_nonneg hβ.le (mul_nonneg (mul_nonneg (by linarith)
      (Real.rpow_nonneg (h0 z hz).le _)) (sq_nonneg _)))
  linarith

private theorem exi_lyap {a : Fin d → ℝ → ℝ} {b : E d → E d} {V : E d → ℝ}
    (hH1 : DiffusionHypotheses d a)
    (hH3 : LyapunovHypotheses d a b V) (hH4 : ComingDownFromInfinityHypotheses d a b V)
    (q : ℝ) : ∃ (R : ℝ) (W : E d → ℝ), 0 < R ∧ ContDiffOn ℝ 2 W (orthant d) ∧
      ∀ z ∈ orthant d, (∃ i, R ≤ z i) → 1 ≤ W z ∧ W z ≤ 2 ∧ gen a b W z ≤ -(2 * q) := by
  obtain ⟨hV, hV0, hVi, -⟩ := hH3
  obtain ⟨C, γ, Rs, hC, hγ, hRs, -, hL⟩ := hH4
  have hsub : orthant d ⊆ closedOrthant d := fun z hz i => (hz i).le
  have hV' := hV.mono hsub
  have hβ : 0 < γ / 2 := by linarith
  have h1 : ∀ᶠ z in spatialInfinity d (closedOrthant d),
      1 ≤ V z ∧ 2 * q ≤ γ / 2 * C * V z ^ (γ / 2) :=
    (hVi.eventually_ge_atTop 1).and ((((tendsto_rpow_atTop hβ).const_mul_atTop
      (mul_pos hβ hC)).comp hVi).eventually_ge_atTop _)
  rw [spatialInfinity, eventually_inf_principal, eventually_comap] at h1
  obtain ⟨R, hR⟩ := eventually_atTop.1 h1
  refine ⟨max R Rs, fun y => 2 - V y ^ (-(γ / 2)), lt_max_of_lt_right hRs,
    contDiffOn_const.sub (hV'.rpow_const_of_ne fun z hz => (hV0 z (hsub hz)).ne'), ?_⟩
  rintro z hz ⟨i, hi⟩
  have h2 : R ≤ ‖z‖ := (le_max_left _ _).trans (hi.trans ((le_abs_self _).trans
    (norm_le_pi_norm z i)))
  obtain ⟨h3, h4⟩ := hR _ h2 z rfl (hsub hz)
  have h5 : V z ^ (-(γ / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h3 (by linarith)
  have h6 : 0 < V z := by linarith
  refine ⟨by linarith, by linarith [Real.rpow_nonneg h6.le (-(γ / 2))], ?_⟩
  refine (exi_gen hV' (fun y hy => hV0 y (hsub hy)) hβ hz fun i =>
    ((hH1 i).2.2.2.1 _ (hz i)).le).trans ?_
  have h7 : gen a b V z ≤ -C * V z ^ (γ + 1) := by
    refine le_of_eq_of_le ?_ (hL z hz fun h => (h i).2.not_ge ((le_max_right _ _).trans hi))
    rw [gen, driftDerivative, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(cd_eq hV' j hz).1, (cd_eq hV' j hz).2]
    ring
  have h8 : V z ^ (-(γ / 2) - 1) * V z ^ (γ + 1) = V z ^ (γ / 2) := by
    rw [← Real.rpow_add h6]; congr 1; ring
  have h9 := mul_le_mul_of_nonneg_left h7
    (mul_nonneg hβ.le (Real.rpow_nonneg h6.le (-(γ / 2) - 1)))
  refine h9.trans ?_
  rw [show γ / 2 * V z ^ (-(γ / 2) - 1) * (-C * V z ^ (γ + 1)) =
    -(γ / 2 * C * (V z ^ (-(γ / 2) - 1) * V z ^ (γ + 1))) by ring, h8]
  linarith

end

section

variable {d : ℕ}

/-- Points of the orthant with a coordinate above `R`. -/
private def exi_far (d : ℕ) (R : ℝ) : Set (E d) := {z | z ∈ orthant d ∧ ∃ i, R < z i}

/-- Bounded exhaustion of `exi_far`. -/
private def exi_O (d : ℕ) (R : ℝ) (n : ℕ) : Set (E d) := box (lo d n) (hi d n) ∩ {z | ∃ i, R < z i}

private theorem exi_far_open (d : ℕ) (R : ℝ) : IsOpen {z : E d | ∃ i, R < z i} := by
  simp only [ofPred_exists]
  exact isOpen_iUnion fun i => isOpen_lt continuous_const (continuous_apply i)

private theorem exi_O_open (R : ℝ) (n : ℕ) : IsOpen (exi_O d R n) :=
  (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).inter (exi_far_open d R)

private theorem exi_O_closure (R : ℝ) (n : ℕ) :
    closure (exi_O d R n) ⊆ {z | z ∈ orthant d ∧ ∃ i, R ≤ z i} := by
  have h : IsClosed (Icc (lo d n) (hi d n) ∩ {z | ∃ i, R ≤ z i}) := by
    refine isClosed_Icc.inter ?_
    simp only [ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (continuous_apply i)
  refine (closure_minimal ?_ h).trans fun z hz =>
    ⟨fun i => (by positivity : (0 : ℝ) < (1 / 2) ^ n).trans_le (hz.1.1 i), hz.2⟩
  exact fun z hz => ⟨⟨fun i => (hz.1 i trivial).1.le, fun i => (hz.1 i trivial).2.le⟩,
    hz.2.imp fun i hi => hi.le⟩

private theorem exi_O_mono (R : ℝ) : Monotone (exi_O d R) := fun n m h z hz =>
  ⟨fun i hi => ⟨(pow_le_pow_of_le_one (by norm_num) (by norm_num) h).trans_lt (hz.1 i hi).1,
    (hz.1 i hi).2.trans_le (pow_le_pow_right₀ (by norm_num) h)⟩, hz.2⟩

private theorem exi_far_sub (R : ℝ) : exi_far d R ⊆ ⋃ n, exi_O d R n := by
  rintro z ⟨hz, hi⟩
  have h : ∀ᶠ n : ℕ in atTop, ∀ i, (1 / 2 : ℝ) ^ n < z i ∧ z i < 2 ^ n :=
    eventually_all.2 fun i => ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num)).eventually_lt_const (hz i)).and
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).eventually_gt_atTop _)
  obtain ⟨n, hn⟩ := h.exists
  exact mem_iUnion.2 ⟨n, fun i _ => hn i, hi⟩

private theorem exi_stay_far (R : ℝ) (t : ℝ≥0) : stay (exi_far d R) t ⊆ ⋃ n, stay (exi_O d R n) t :=
    by
  intro w hw
  obtain ⟨n, hn⟩ := (isCompact_Icc.image w.continuous).elim_directed_cover (exi_O d R)
    (exi_O_open R) (s := w '' Icc 0 t) (by
      rintro _ ⟨r, hr, rfl⟩
      exact exi_far_sub R (hw r hr.2)) (exi_O_mono R).directed_le
  exact mem_iUnion.2 ⟨n, fun r hr => hn ⟨r, ⟨zero_le, hr⟩, rfl⟩⟩

private theorem exi_integrand {l R : ℝ} (hl : 0 < l) (w : Path d) :
    (if boxExitTime d (R + 1) w = ⊤ then ⊤
      else ENNReal.ofReal (Real.exp (l * (boxExitTime d (R + 1) w).toReal))) ≤
    1 + ∑' n : ℕ, (stay (exi_far d R) n).indicator
      (fun _ => ENNReal.ofReal (Real.exp (l * (n + 1)))) w := by
  have hk : ∀ r : ℝ≥0, (r : ℝ≥0∞) < boxExitTime d (R + 1) w → w r ∈ exi_far d R := by
    intro r hr
    have h := not_not.1 (notMem_of_lt_hittingAfter hr zero_le)
    refine ⟨h.1, ?_⟩
    by_contra! h2
    exact h.2 fun i => ⟨h.1 i, (h2 i).trans_lt (lt_add_one R)⟩
  split_ifs with hT
  · refine le_add_left ?_
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero]
    refine tsum_le_tsum fun n => ?_
    rw [indicator_of_mem fun r _ => hk r (hT ▸ ENNReal.coe_lt_top), ENNReal.one_le_ofReal]
    exact Real.one_le_exp (by positivity)
  · lift boxExitTime d (R + 1) w to ℝ≥0 using hT with τ
    rcases eq_or_ne τ 0 with rfl | h0
    · simp
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 (pos_iff_ne_zero.2 h0)).ne'
    have h1 : τ ≤ n + 1 := by exact_mod_cast hn ▸ Nat.le_ceil τ
    have h2 : (n : ℝ≥0) < τ := Nat.lt_ceil.1 (hn ▸ n.lt_succ_self)
    refine le_add_left (le_trans ?_ (le_tsum _ n))
    rw [indicator_of_mem fun r hr => hk r (ENNReal.coe_lt_coe.2 (hr.trans_lt h2))]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hl.le))
    exact_mod_cast h1

private theorem exit_moment {a : Fin d → ℝ → ℝ} {b : E d → E d} {V : E d → ℝ}
    (hH1 : DiffusionHypotheses d a) (hH2 : DriftHypotheses d b)
    (hH3 : LyapunovHypotheses d a b V) (hH4 : ComingDownFromInfinityHypotheses d a b V)
    {P : orthant d → Measure (Path d)} (hmodel : ∀ x, IsAbsorbedDiffusionLaw d a b x (P x))
    (l : ℝ) (hl : 0 < l) : ∃ (R : ℝ) (M : ℝ≥0∞), 0 < R ∧ M < ⊤ ∧
      ∀ x : orthant d, x.val ∉ positiveBox d R → exponentialExitMoment d P l R x ≤ M := by
  obtain ⟨R, W, hR, hW, hWR⟩ := exi_lyap hH1 hH3 hH4 (Real.exp (l + 1))
  have ha : ∀ i, ContinuousOn (a i) (Ioi 0) := fun i =>
    (hH1 i).1.continuousOn.mono Ioi_subset_Ici_self
  have hb : ContinuousOn b (orthant d) := continuousOn_pi.2 fun i =>
    (hH2.1 i).continuousOn.mono fun z hz j => (hz j).le
  have hfo : IsOpen (exi_far d R) := (exi_isOpen d).inter (exi_far_open d R)
  have hs : Summable fun n : ℕ => 2 * Real.exp l * Real.exp (-1) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (by simp)).mul_left _
  refine ⟨R + 1, 1 + ∑' n : ℕ, ENNReal.ofReal (2 * Real.exp l * Real.exp (-1) ^ n),
    by linarith, ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hs.tsum_ofReal_lt_top⟩, fun x _ => ?_⟩
  have := (hmodel x).1
  refine (lintegral_mono fun w => exi_integrand hl w).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
    lintegral_tsum fun n : ℕ => (measurable_const.indicator (exi_stay_meas hfo n)).aemeasurable]
  gcongr with n
  rw [lintegral_indicator_const (exi_stay_meas hfo n)]
  have h1 : P x (stay (exi_far d R) n) ≤ ENNReal.ofReal (2 * (Real.exp (l + 1))⁻¹ ^ n) := by
    refine (measure_mono (exi_stay_far R n)).trans ?_
    have hmo : Monotone fun k => stay (exi_O d R k) n := fun i j h w hw r hr =>
      exi_O_mono R h (hw r hr)
    rw [hmo.measure_iUnion]
    refine iSup_le fun k => ?_
    rw [← ofReal_measureReal]
    have hc := exi_O_closure (d := d) R k
    have hc' := subset_closure.trans hc
    exact ENNReal.ofReal_le_ofReal (exi_decay ha hb (hmodel x) (exi_O_open R k)
      (hc.trans fun z hz => hz.1) ((Metric.isBounded_Icc (lo d k) (hi d k)).subset fun z hz =>
        ⟨fun i => (hz.1 i trivial).1.le, fun i => (hz.1 i trivial).2.le⟩) hW
      (fun y hy => (hWR y (hc hy).1 (hc hy).2).1) (fun y hy => (hWR y (hc' hy).1 (hc' hy).2).2.1)
      (Real.one_le_exp (by linarith)) (fun y hy => (hWR y (hc' hy).1 (hc' hy).2).2.2) n)
  refine (mul_le_mul_right h1 _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add,
    mul_assoc, ← Real.exp_add]
  congr 2
  ring

end

section

/-! Kernels of the killed process in the new coordinates. -/

variable {d : ℕ}

private theorem kdm_open (d : ℕ) : IsOpen (orthant d) := by
  have : orthant d = ⋂ i, {z : Fin d → ℝ | 0 < z i} := by ext; simp [orthant]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

private theorem kdm_ev : Continuous fun z : ℝ × Path d => z.2 z.1.toNNReal :=
  continuous_eval.comp (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst))

private theorem kdm_ev1 (t : ℝ≥0) : Continuous fun w : Path d => w t := continuous_eval_const t

/-- The paths that stay in an open set form an open set, jointly in the time. -/
private theorem kdm_stay {O : Set (E d)} (hO : IsOpen O) :
    IsOpen {z : ℝ × Path d | z.2 ∈ stay O z.1.toNNReal} := by
  have h1 : {z : ℝ × Path d | z.2 ∈ stay O z.1.toNNReal} =
      {z | ∀ s ∈ Icc (0 : ℝ≥0) 1, z.2 (s * z.1.toNNReal) ∈ O} := by
    ext z
    refine ⟨fun h s hs => h _ (mul_le_of_le_one_left' hs.2), fun h r hr => ?_⟩
    rcases eq_or_ne z.1.toNNReal 0 with h0 | h0
    · have := h 0 ⟨le_rfl, zero_le_one⟩
      rwa [zero_mul, ← nonpos_iff_eq_zero.1 (h0 ▸ hr)] at this
    · have := h (r / z.1.toNNReal) ⟨zero_le, div_le_one_of_le₀ hr zero_le⟩
      rwa [div_mul_cancel₀ _ h0] at this
  rw [h1, isOpen_iff_mem_nhds]
  intro z hz
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
  have h2 : Continuous fun q : (ℝ × Path d) × ℝ≥0 => q.1.2 (q.2 * q.1.1.toNNReal) :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.mul
      (continuous_real_toNNReal.comp (continuous_fst.comp continuous_fst))))
  exact h2.continuousAt.eventually_mem (hO.mem_nhds (hz s hs))

open Classical in
/-- Common form of `PP` and `QQ`. -/
private def kdm_K (P : orthant d → Measure (Path d)) (a : Fin d → ℝ → ℝ) (S : ℝ → Set (Path d))
    (t : ℝ)
    (x : E d) : Measure (E d) :=
  if h : Phi a x ∈ orthant d ∧ x ∈ orthant d then
    ((P ⟨Phi a x, h.1⟩).restrict (S t)).map fun w => Psi a (w t.toNNReal)
  else 0

section

variable {a : Fin d → ℝ → ℝ} {P : orthant d → Measure (Path d)} {S : ℝ → Set (Path d)}

private theorem kdm_out {x : E d} (hx : x ∉ orthant d) (t : ℝ) : kdm_K P a S t x = 0 :=
  dite_eq_right fun h => hx h.2

private theorem kdm_meas1 (hS : MeasurableSet {z : ℝ × Path d | z.2 ∈ S z.1}) (t : ℝ) :
    MeasurableSet (S t) := (measurable_const.prodMk measurable_id : Measurable fun w => (t, w)) hS

private theorem kdm_ae (h : DiffusionHypotheses d a)
    (hS : MeasurableSet {z : ℝ × Path d | z.2 ∈ S z.1})
    (hS' : ∀ t, ∀ w ∈ S t, w t.toNNReal ∈ orthant d) (t : ℝ) (m : Measure (Path d)) :
    AEMeasurable (fun w => Psi a (w t.toNNReal)) (m.restrict (S t)) :=
  ((Psi_props h).2.2.1.continuousOn.comp (kdm_ev1 _).continuousOn (hS' t)).aemeasurable
    (kdm_meas1 hS t)

private theorem kdm_apply (h : DiffusionHypotheses d a)
    (hS : MeasurableSet {z : ℝ × Path d | z.2 ∈ S z.1})
    (hS' : ∀ t, ∀ w ∈ S t, w t.toNNReal ∈ orthant d) {x : E d} (hx : x ∈ orthant d) (t : ℝ)
    {A : Set (E d)} (hA : MeasurableSet A) :
    kdm_K P a S t x A = P ⟨Phi a x, ((Psi_props h).2.1 x hx).1⟩
      {w | w ∈ S t ∧ Psi a (w t.toNNReal) ∈ A} := by
  rw [kdm_K, dite_eq_left ⟨((Psi_props h).2.1 x hx).1, hx⟩,
    Measure.map_apply_of_aemeasurable (kdm_ae h hS hS' t _) hA,
    Measure.restrict_apply' (kdm_meas1 hS t)]
  congr 1
  ext w
  exact and_comm

private theorem kdm_meas (h : DiffusionHypotheses d a) (hP : Measurable P)
    [hP1 : ∀ x, IsProbabilityMeasure (P x)]
    (hS : MeasurableSet {z : ℝ × Path d | z.2 ∈ S z.1})
    (hS' : ∀ t, ∀ w ∈ S t, w t.toNNReal ∈ orthant d) :
    Measurable fun z : ℝ × E d => kdm_K P a S z.1 z.2 := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have h0 : MeasurableSet {z : ℝ × E d | z.2 ∈ orthant d} :=
    measurable_snd (kdm_open d).measurableSet
  refine measurable_of_restrict_of_restrict_compl h0 ?_ ?_
  · let κ : ProbabilityTheory.Kernel (ℝ × orthant d) (Path d) := ⟨fun z => P z.2,
      hP.comp measurable_snd⟩
    have : ProbabilityTheory.IsMarkovKernel κ := ⟨fun z => hP1 z.2⟩
    have hA' : MeasurableSet (orthant d ∩ Psi a ⁻¹' A) := by
      have h1 := (continuousOn_iff_continuous_domRestrict.1
        (Psi_props h).2.2.1.continuousOn).measurable hA
      have h2 := (kdm_open d).measurableSet.subtype_image h1
      convert h2 using 1
      ext z
      exact ⟨fun hz => ⟨⟨z, hz.1⟩, hz.2, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ ⟨y.2, hy⟩⟩
    have hT : MeasurableSet {z : (ℝ × orthant d) × Path d | z.2 ∈ S z.1.1 ∧
        Psi a (z.2 z.1.1.toNNReal) ∈ A} := by
      have h3 : Measurable fun z : (ℝ × orthant d) × Path d => (z.1.1, z.2) :=
        (measurable_fst.comp measurable_fst).prodMk measurable_snd
      convert (h3 hS).inter (h3 (kdm_ev.measurable hA')) using 1
      ext z
      exact ⟨fun hz => ⟨hz.1, hS' _ _ hz.1, hz.2⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩
    have h4 := ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ) hT
    have h5 : Measurable fun z : {z : ℝ × E d | z.2 ∈ orthant d} =>
        ((z.1.1, ⟨Phi a z.1.2, ((Psi_props h).2.1 _ z.2).1⟩) : ℝ × orthant d) := by
      refine (measurable_fst.comp measurable_subtype_coe).prodMk (Continuous.measurable ?_)
      exact Continuous.subtype_mk ((Psi_props h).2.2.2.continuousOn.comp_continuous
        (continuous_snd.comp continuous_subtype_val) fun z => z.2) _
    convert h4.comp h5 using 1
    ext z
    exact kdm_apply h hS hS' z.2 _ hA
  · convert measurable_const (a := (0 : ℝ≥0∞)) using 1
    ext z
    change kdm_K P a S z.1.1 z.1.2 A = 0
    rw [kdm_out z.2]; rfl

private theorem kdm_int (h : DiffusionHypotheses d a)
    (hS : MeasurableSet {z : ℝ × Path d | z.2 ∈ S z.1})
    (hS' : ∀ t, ∀ w ∈ S t, w t.toNNReal ∈ orthant d) {x : E d} (hx : x ∈ orthant d) (t : ℝ)
    {g g' : E d → ℝ} (hg : Measurable g') (hgg : EqOn g g' (orthant d)) :
    ∫ y, g y ∂kdm_K P a S t x =
      ∫ w in S t, g (Psi a (w t.toNNReal)) ∂P ⟨Phi a x, ((Psi_props h).2.1 x hx).1⟩ := by
  have h1 : kdm_K P a S t x (orthant d)ᶜ = 0 := by
    rw [kdm_apply h hS hS' hx t (kdm_open d).measurableSet.compl]
    refine measure_mono_null (t := ∅) (fun w hw => ?_) measure_empty
    exact hw.2 ((Psi_props h).1 _ (hS' _ _ hw.1)).1
  have h2 : kdm_K P a S t x = ((P ⟨Phi a x, ((Psi_props h).2.1 x hx).1⟩).restrict (S t)).map
      fun w => Psi a (w t.toNNReal) := dite_eq_left ⟨((Psi_props h).2.1 x hx).1, hx⟩
  rw [h2] at h1 ⊢
  exact integral_map (kdm_ae h hS hS' t _) ⟨g', hg.stronglyMeasurable,
    (measure_eq_zero_iff_ae_notMem.1 h1).mono fun y hy => hgg (not_not.1 hy)⟩

end

end

section

/-! The killed kernels satisfy the conditions `KD`. -/

variable {d : ℕ}

private theorem kdm_box {α β : E d} (hα : ∀ i, 0 < α i) : box α β ⊆ orthant d :=
  fun _ hx i => (hα i).trans (hx i trivial).1

private theorem kdm_box_open (α β : E d) : IsOpen (box α β) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

/-- The part of the orthant that `Psi a` maps into the box. -/
private def kdm_O (a : Fin d → ℝ → ℝ) (α β : E d) : Set (E d) := orthant d ∩ Psi a ⁻¹' box α β

section

variable {a : Fin d → ℝ → ℝ} {b : E d → E d} {P : orthant d → Measure (Path d)}

private theorem kdm_O_open (h : DiffusionHypotheses d a) (α β : E d) : IsOpen (kdm_O a α β) :=
  (Psi_props h).2.2.1.continuousOn.isOpen_inter_preimage (kdm_open d) (kdm_box_open α β)

private theorem kdm_O_cl (h : DiffusionHypotheses d a) {α β : E d} (hα : ∀ i, 0 < α i) :
    IsCompact (Phi a '' Icc α β) ∧ closure (kdm_O a α β) ⊆ Phi a '' Icc α β ∧
      Phi a '' Icc α β ⊆ orthant d := by
  have h1 : Icc α β ⊆ orthant d := fun x hx i => (hα i).trans_le (hx.1 i)
  have h2 : IsCompact (Phi a '' Icc α β) :=
    isCompact_Icc.image_of_continuousOn ((Psi_props h).2.2.2.continuousOn.mono h1)
  refine ⟨h2, closure_minimal (fun z hz => ⟨Psi a z, ?_, ((Psi_props h).1 z hz.1).2⟩)
    h2.isClosed, fun z ⟨x, hx, e⟩ => e ▸ ((Psi_props h).2.1 x (h1 hx)).1⟩
  exact ⟨fun i => (hz.2 i trivial).1.le, fun i => (hz.2 i trivial).2.le⟩

private theorem kdm_O_fr (h : DiffusionHypotheses d a) {α β : E d} (hα : ∀ i, 0 < α i)
    (hαβ : ∀ i, α i < β i) {z : E d} (hz : z ∈ frontier (kdm_O a α β)) :
    Psi a z ∈ frontier (box α β) := by
  rw [(kdm_O_open h α β).frontier_eq] at hz
  obtain ⟨x, hx, e⟩ := (kdm_O_cl h hα).2.1 hz.1
  have hx' : x ∈ orthant d := fun i => (hα i).trans_le (hx.1 i)
  have h2 : Psi a z = x := e ▸ ((Psi_props h).2.1 x hx').2
  rw [(kdm_box_open α β).frontier_eq, h2]
  refine ⟨?_, fun h3 => hz.2 ⟨e ▸ ((Psi_props h).2.1 x hx').1, ?_⟩⟩
  · rw [box, closure_pi_set]
    intro i _
    change x i ∈ closure (Ioo (α i) (β i))
    rw [closure_Ioo (hαβ i).ne]
    exact ⟨hx.1 i, hx.2 i⟩
  · rwa [mem_preimage, h2]

/-- The events defining `QQ`. -/
private def kdm_S (a : Fin d → ℝ → ℝ) (α β : E d) (t : ℝ) : Set (Path d) := stay (kdm_O a α β)
    t.toNNReal

/-- The events defining `PP`. -/
private def kdm_T (d : ℕ) (t : ℝ) : Set (Path d) := {w | w t.toNNReal ∈ orthant d}

private theorem kdm_S_meas (h : DiffusionHypotheses d a) (α β : E d) :
    MeasurableSet {z : ℝ × Path d | z.2 ∈ kdm_S a α β z.1} :=
  (kdm_stay (kdm_O_open h α β)).measurableSet

private theorem kdm_T_meas (d : ℕ) : MeasurableSet {z : ℝ × Path d | z.2 ∈ kdm_T d z.1} :=
  kdm_ev.measurable (kdm_open d).measurableSet

private theorem kdm_ST (α β : E d) (t : ℝ) : ∀ w ∈ kdm_S a α β t, w t.toNNReal ∈ orthant d :=
  fun _ hw => (hw _ le_rfl).1

private theorem kdm_fwd (hH1 : DiffusionHypotheses d a) (hH2 : DriftHypotheses d b)
    (hmodel : ∀ x, IsAbsorbedDiffusionLaw d a b x (P x)) (α β : E d) (hα : ∀ i, 0 < α i)
    (x : E d) (hx : x ∈ box α β) (f : E d → ℝ) (hf : ContDiffOn ℝ 2 f (orthant d))
    (h0 : ∀ y ∈ frontier (box α β), 0 ≤ f y) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ y, f y ∂QQ P a α β t x ≤ (∫ y, f y ∂QQ P a α β s x) +
      ∫ r in s..t, ∫ y, LL (drift a b) f y ∂QQ P a α β r x := by
  classical
  have hx' := kdm_box hα hx
  have hpw : ∀ {F : Type} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] {g : E d → F},
      ContinuousOn g (orthant d) → Measurable ((orthant d).piecewise g 0) := fun hg =>
    hg.measurable_piecewise continuousOn_const (kdm_open d).measurableSet
  have hpd : ∀ (g : E d → ℝ) (i : Fin d), Measurable (pd i g) := fun g i =>
    measurable_fderiv_apply_const ℝ g _
  have h1 : ∀ r, ∫ y, f y ∂QQ P a α β r x = ∫ w in stay (kdm_O a α β) r.toNNReal,
      (f ∘ Psi a) (w r.toNNReal) ∂P ⟨Phi a x, ((Psi_props hH1).2.1 x hx').1⟩ := fun r =>
    kdm_int hH1 (kdm_S_meas hH1 α β) (kdm_ST α β) hx' r (hpw hf.continuousOn)
      (piecewise_eqOn _ _ _).symm
  have h2 : ∀ r, ∫ y, LL (drift a b) f y ∂QQ P a α β r x =
      ∫ w in stay (kdm_O a α β) r.toNNReal, gen a b (f ∘ Psi a) (w r.toNNReal)
        ∂P ⟨Phi a x, ((Psi_props hH1).2.1 x hx').1⟩ := fun r => by
    refine (kdm_int hH1 (kdm_S_meas hH1 α β) (kdm_ST α β) hx' r
      (g' := LL ((orthant d).piecewise (drift a b) 0) f) ?_ fun y hy => ?_).trans ?_
    · exact Finset.measurable_sum _ fun i _ => ((hpd _ i).div_const 2).add
        (((measurable_pi_apply i).comp (hpw (drift_smooth hH1 hH2).continuousOn)).mul (hpd _ i))
    · simp only [LL, piecewise_eq_of_mem _ _ _ hy]
    · exact setIntegral_congr_fun (kdm_meas1 (kdm_S_meas hH1 α β) r) fun w hw =>
        (gen_comp hH1 hf (kdm_ST α β r w hw)).symm
  have hO := kdm_O_cl hH1 (β := β) hα
  have h3 := dynkin_le (fun i => (hH1 i).1.continuousOn.mono Ioi_subset_Ici_self)
    (continuousOn_pi.2 fun i => (hH2.1 i).continuousOn.mono fun z hz j => (hz j).le)
    (hmodel ⟨Phi a x, ((Psi_props hH1).2.1 x hx').1⟩) (kdm_O_open hH1 α β) (hO.2.1.trans hO.2.2)
    (hO.1.isBounded.subset (subset_closure.trans hO.2.1))
    (hf.comp (Psi_props hH1).2.2.1 fun z hz => ((Psi_props hH1).1 z hz).1)
    (fun y hy => h0 _ (kdm_O_fr hH1 hα (fun i => (hx i trivial).1.trans (hx i trivial).2) hy))
    (Real.toNNReal_le_toNNReal hst)
  rw [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ (hs.trans hst)] at h3
  simp only [h1, h2]
  exact h3

private theorem kdm_mono (d : ℕ) : Monotone fun n : ℕ => box (lo d n) (hi d n) :=
  fun _ _ hmn _ hx i _ =>
    ⟨(pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn).trans_lt (hx i trivial).1,
      (hx i trivial).2.trans_le (pow_le_pow_right₀ (by norm_num) hmn)⟩

private theorem kdm_cover {x : E d} (hx : x ∈ orthant d) : ∃ n : ℕ, x ∈ box (lo d n) (hi d n) := by
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ i, x i ∈ Ioo ((1 / 2 : ℝ) ^ n) (2 ^ n) :=
    eventually_all.2 fun i => ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num)).eventually_lt_const (hx i)).and
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop (x i))
  obtain ⟨n, hn⟩ := h1.exists
  exact ⟨n, fun i _ => hn i⟩

private theorem kdm_exh (hH1 : DiffusionHypotheses d a)
    (hmodel : ∀ x, IsAbsorbedDiffusionLaw d a b x (P x)) (t : ℝ) (x : E d) (hx : x ∈ orthant d)
    (A : Set (E d)) (hA : MeasurableSet A) :
    Tendsto (fun n : ℕ => QQ P a (lo d n) (hi d n) t x A) atTop (𝓝 (PP P a t x A)) := by
  have h1 : ∀ n : ℕ, QQ P a (lo d n) (hi d n) t x A = _ := fun n =>
    kdm_apply hH1 (kdm_S_meas hH1 _ _) (kdm_ST _ _) hx t hA
  have h2 : PP P a t x A = _ := kdm_apply hH1 (kdm_T_meas d) (fun _ _ hw => hw) hx t hA
  have hm : Monotone fun n : ℕ => kdm_O a (lo d n) (hi d n) := fun _ _ hmn =>
    inter_subset_inter_right _ (preimage_mono (kdm_mono d hmn))
  simp only [h1, h2]
  have h6 : Monotone fun n : ℕ => {w | w ∈ kdm_S a (lo d n) (hi d n) t ∧
      Psi a (w t.toNNReal) ∈ A} := fun m n hmn w hw => ⟨fun r hr => hm hmn (hw.1 r hr), hw.2⟩
  refine (tendsto_measure_iUnion_atTop h6).trans_eq (congrArg 𝓝 (measure_congr ?_))
  filter_upwards [(hmodel ⟨Phi a x, ((Psi_props hH1).2.1 x hx).1⟩).2.1] with w hw
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.1 hz
    exact ⟨kdm_ST _ _ _ _ hn.1, hn.2⟩
  have h3 : w '' Icc 0 t.toNNReal ⊆ ⋃ n : ℕ, kdm_O a (lo d n) (hi d n) := by
    rintro _ ⟨r, hr, rfl⟩
    have h4 : w r ∈ orthant d := by
      by_contra hc
      obtain ⟨i, hi⟩ := not_forall.1 hc
      have h5 := hw.2.2 r _ hr.2 ⟨hw.2.1 r, i, le_antisymm (not_lt.1 hi) (hw.2.1 r i)⟩
      exact hc (h5 ▸ hz.1)
    obtain ⟨n, hn⟩ := kdm_cover ((Psi_props hH1).1 _ h4).1
    exact mem_iUnion.2 ⟨n, h4, hn⟩
  obtain ⟨n, hn⟩ := (isCompact_Icc.image w.continuous).elim_directed_cover _
    (fun n : ℕ => kdm_O_open hH1 _ _) h3 hm.directed_le
  exact mem_iUnion.2 ⟨n, fun r hr => hn ⟨r, ⟨zero_le, hr⟩, rfl⟩, hz.2⟩

private theorem kdm_zero (hH1 : DiffusionHypotheses d a)
    (hmodel : ∀ x, IsAbsorbedDiffusionLaw d a b x (P x)) {S : ℝ → Set (Path d)}
    (hS : MeasurableSet {z : ℝ × Path d | z.2 ∈ S z.1})
    (hS' : ∀ t, ∀ w ∈ S t, w t.toNNReal ∈ orthant d) {x : E d} (hx : x ∈ orthant d)
    (h0 : ∀ w : Path d, w 0 = Phi a x → w ∈ S 0) : kdm_K P a S 0 x = Measure.dirac x := by
  have h1 := hmodel ⟨Phi a x, ((Psi_props hH1).2.1 x hx).1⟩
  have := h1.1
  ext A hA
  rw [kdm_apply hH1 hS hS' hx 0 hA, Measure.dirac_apply' _ hA]
  have h2 : ∀ᵐ w ∂P ⟨Phi a x, ((Psi_props hH1).2.1 x hx).1⟩,
      (w ∈ S 0 ∧ Psi a (w (0 : ℝ).toNNReal) ∈ A) ↔ x ∈ A := by
    filter_upwards [h1.2.1] with w hw
    rw [Real.toNNReal_zero, hw.1, ((Psi_props hH1).2.1 x hx).2]
    exact and_iff_right (h0 w hw.1)
  rw [measure_congr (t := {_w | x ∈ A}) (h2.mono fun w hw => hw)]
  by_cases hxA : x ∈ A <;> simp [hxA]

private theorem KD_of_model {a : Fin d → ℝ → ℝ} {b : E d → E d} (hH1 : DiffusionHypotheses d a)
    (hH2 : DriftHypotheses d b) {P : orthant d → Measure (Path d)} (hPmeas : Measurable P)
    (hmodel : ∀ x, IsAbsorbedDiffusionLaw d a b x (P x)) :
    KD d (drift a b) (PP P a) (QQ P a) := by
  have hP1 : ∀ x, IsProbabilityMeasure (P x) := fun x => (hmodel x).1
  have hT : ∀ t, ∀ w ∈ kdm_T d t, w t.toNNReal ∈ orthant d := fun _ _ hw => hw
  have hp : ∀ t {x : E d} (hx : x ∈ orthant d) {A : Set (E d)}, MeasurableSet A →
      PP P a t x A = _ := fun t x hx A hA => kdm_apply hH1 (kdm_T_meas d) hT hx t hA
  have hq : ∀ α β t {x : E d} (hx : x ∈ orthant d) {A : Set (E d)}, MeasurableSet A →
      QQ P a α β t x A = _ := fun α β t x hx A hA =>
    kdm_apply hH1 (kdm_S_meas hH1 α β) (kdm_ST α β) hx t hA
  have hp0 : ∀ t {x : E d}, x ∉ orthant d → PP P a t x = 0 := fun t x hx =>
    kdm_out (S := kdm_T d) hx t
  have hq0 : ∀ α β t {x : E d}, x ∉ orthant d → QQ P a α β t x = 0 := fun α β t x hx =>
    kdm_out (S := kdm_S a α β) hx t
  refine ⟨drift_smooth hH1 hH2, kdm_meas hH1 hPmeas (kdm_T_meas d) hT, fun t x => ?_,
    fun t x => ?_, fun x hx => ?_, fun α β => kdm_meas hH1 hPmeas (kdm_S_meas hH1 α β)
    (kdm_ST α β), fun α β t x => ?_, fun α β t x hx => ?_, fun α β hα t x => ?_,
    fun α β α' β' hα hb t x => ?_, fun α β hα x hx => ?_, kdm_exh hH1 hmodel,
    kdm_fwd hH1 hH2 hmodel⟩
  · by_cases hx : x ∈ orthant d
    · rw [hp t hx .univ]; exact prob_le_one
    · rw [hp0 t hx]; exact zero_le
  · by_cases hx : x ∈ orthant d
    · rw [hp t hx (kdm_open d).measurableSet.compl]
      exact measure_mono_null (t := ∅) (fun w hw => hw.2 ((Psi_props hH1).1 _ hw.1).1) measure_empty
    · rw [hp0 t hx]; rfl
  · exact kdm_zero hH1 hmodel (kdm_T_meas d) hT hx fun w hw => by
      rw [kdm_T, mem_ofPred_eq, Real.toNNReal_zero, hw]
      exact ((Psi_props hH1).2.1 x hx).1
  · by_cases hx : x ∈ orthant d
    · rw [hq α β t hx (kdm_box_open α β).measurableSet.compl]
      exact measure_mono_null (t := ∅) (fun w hw => hw.2 (hw.1 _ le_rfl).2) measure_empty
    · rw [hq0 α β t hx]; rfl
  · by_cases hx' : x ∈ orthant d
    · rw [← Measure.measure_univ_eq_zero, hq α β t hx' .univ, measure_eq_zero_iff_ae_notMem]
      filter_upwards [(hmodel ⟨Phi a x, ((Psi_props hH1).2.1 x hx').1⟩).2.1] with w hw hc
      have := (hc.1 0 zero_le).2
      rw [mem_preimage, hw.1, ((Psi_props hH1).2.1 x hx').2] at this
      exact hx this
    · exact hq0 α β t hx'
  · by_cases hx : x ∈ orthant d
    · refine Measure.le_iff.2 fun A hA => ?_
      rw [hq α β t hx hA, hp t hx hA]
      exact measure_mono fun w hw => ⟨kdm_ST α β t w hw.1, hw.2⟩
    · rw [hq0 α β t hx]; exact Measure.zero_le _
  · by_cases hx : x ∈ orthant d
    · refine Measure.le_iff.2 fun A hA => ?_
      rw [hq α β t hx hA, hq α' β' t hx hA]
      exact measure_mono fun w hw => ⟨fun r hr => ⟨(hw.1 r hr).1, hb (hw.1 r hr).2⟩, hw.2⟩
    · rw [hq0 α β t hx]; exact Measure.zero_le _
  · have hx' := kdm_box hα hx
    refine kdm_zero hH1 hmodel (kdm_S_meas hH1 α β) (kdm_ST α β) hx' fun w hw r hr => ?_
    rw [Real.toNNReal_zero] at hr
    have h1 := (Psi_props hH1).2.1 x hx'
    rw [nonpos_iff_eq_zero.1 hr, hw]
    exact ⟨h1.1, by rwa [mem_preimage, h1.2]⟩

end

end

section

/-! Tightness: calculus on the orthant. -/

variable {d : ℕ}

private theorem tig_open : IsOpen (orthant d) := by
  simp only [orthant, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

private theorem tig_nhds {z : E d} (hz : z ∈ orthant d) : orthant d ∈ 𝓝 z := tig_open.mem_nhds hz

private theorem tig_da {f : E d → ℝ} (hf : ContDiffOn ℝ 2 f (orthant d)) {z : E d}
    (hz : z ∈ orthant d) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt (tig_nhds hz)).differentiableAt (by norm_num)

private theorem tig_da2 {f : E d → ℝ} (hf : ContDiffOn ℝ 2 f (orthant d)) (i : Fin d) {z : E d}
    (hz : z ∈ orthant d) : DifferentiableAt ℝ (pd i f) z :=
  (((hf.contDiffAt (tig_nhds hz)).fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).clm_apply (differentiableAt_const _)

private theorem tig_pd_congr {f g : E d → ℝ} {z : E d} (h : f =ᶠ[𝓝 z] g) (i : Fin d) :
    pd i f =ᶠ[𝓝 z] pd i g := (h.fderiv (𝕜 := ℝ)).mono fun y hy => by simp only [pd, hy]

private theorem tig_gen_congr {a : Fin d → ℝ → ℝ} {b : E d → E d} {f g : E d → ℝ} {z : E d}
    (h : f =ᶠ[𝓝 z] g) : gen a b f z = gen a b g z :=
  Finset.sum_congr rfl fun i _ => by
    rw [(tig_pd_congr h i).eq_of_nhds, (tig_pd_congr (tig_pd_congr h i) i).eq_of_nhds]

private theorem tig_pd_mul {u v : E d → ℝ} {z : E d} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) (i : Fin d) :
    pd i (fun y => u y * v y) z = u z * pd i v z + v z * pd i u z := by
  simp [pd, fderiv_fun_mul hu hv]

private theorem tig_pd_add {u v : E d → ℝ} {z : E d} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) (i : Fin d) :
    pd i (fun y => u y + v y) z = pd i u z + pd i v z := by
  simp [pd, fderiv_fun_add hu hv]

private theorem tig_pd_comp {F : ℝ → ℝ} {F' : ℝ} {v : E d → ℝ} {z : E d}
    (hF : HasDerivAt F F' (v z))
    (hv : DifferentiableAt ℝ v z) (i : Fin d) :
    pd i (fun y => F (v y)) z = F' * pd i v z := by
  have h := (hF.comp_hasFDerivAt z hv.hasFDerivAt).fderiv
  simp only [pd]
  rw [show (fun y => F (v y)) = F ∘ v from rfl, h]
  simp

private theorem tig_gen_mul {a : Fin d → ℝ → ℝ} {b : E d → E d} {u v : E d → ℝ}
    (hu : ContDiffOn ℝ 2 u (orthant d)) (hv : ContDiffOn ℝ 2 v (orthant d)) {z : E d}
    (hz : z ∈ orthant d) :
    gen a b (fun y => u y * v y) z = u z * gen a b v z + v z * gen a b u z +
      ∑ i, a i (z i) * (pd i u z * pd i v z) := by
  simp only [gen, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : pd i (fun y => u y * v y) =ᶠ[𝓝 z] fun y => u y * pd i v y + v y * pd i u y :=
    Filter.eventually_of_mem (tig_nhds hz) fun y hy => tig_pd_mul (tig_da hu hy) (tig_da hv hy) i
  rw [(tig_pd_congr h i).eq_of_nhds, h.eq_of_nhds, tig_pd_add
    ((tig_da hu hz).fun_mul (tig_da2 hv i hz)) ((tig_da hv hz).fun_mul (tig_da2 hu i hz)),
    tig_pd_mul (tig_da hu hz) (tig_da2 hv i hz), tig_pd_mul (tig_da hv hz) (tig_da2 hu i hz)]
  ring

private theorem tig_gen_comp {a : Fin d → ℝ → ℝ} {b : E d → E d} {v : E d → ℝ} {F F1 F2 : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (orthant d)) (h1 : ∀ y ∈ orthant d, HasDerivAt F (F1 (v y)) (v y))
    (h2 : ∀ y ∈ orthant d, HasDerivAt F1 (F2 (v y)) (v y)) {z : E d} (hz : z ∈ orthant d) :
    gen a b (fun y => F (v y)) z = F1 (v z) * gen a b v z +
      F2 (v z) / 2 * ∑ i, a i (z i) * pd i v z ^ 2 := by
  simp only [gen, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : pd i (fun y => F (v y)) =ᶠ[𝓝 z] fun y => F1 (v y) * pd i v y :=
    Filter.eventually_of_mem (tig_nhds hz) fun y hy => tig_pd_comp (h1 y hy) (tig_da hv hy) i
  rw [(tig_pd_congr h i).eq_of_nhds, h.eq_of_nhds, tig_pd_mul (u := fun y => F1 (v y))
    ((h2 z hz).differentiableAt.comp z (tig_da hv hz)) (tig_da2 hv i hz),
    tig_pd_comp (h2 z hz) (tig_da hv hz)]
  ring

private theorem tig_pd_sum {h : ℝ → ℝ} {h' : ℝ → ℝ} {z : E d}
    (H : ∀ j, HasDerivAt h (h' (z j)) (z j))
    (i : Fin d) : pd i (fun y : E d => ∑ j, h (y j)) z = h' (z i) := by
  have : HasFDerivAt (fun y : E d => ∑ j, h (y j))
      (∑ j, h' (z j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) z :=
    HasFDerivAt.fun_sum fun j _ => (H j).comp_hasFDerivAt z (hasFDerivAt_apply j z)
  simp [pd, this.fderiv, Pi.single_apply]

private theorem tig_pd_coord {h : ℝ → ℝ} {h' : ℝ} {z : E d} (i : Fin d)
    (H : HasDerivAt h h' (z i)) :
    pd i (fun y : E d => h (y i)) z = h' := by
  have := (H.comp_hasFDerivAt z (hasFDerivAt_apply (𝕜 := ℝ) i z)).fderiv
  simp only [pd]
  rw [show (fun y : E d => h (y i)) = h ∘ fun y => y i from rfl, this]
  simp

private theorem tig_closed : IsClosed (closedOrthant d) := by
  simp only [closedOrthant, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)

private theorem tig_convex : Convex ℝ (closedOrthant d) := fun _ hx _ hy _ _ hs ht _ i =>
  add_nonneg (mul_nonneg hs (hx i)) (mul_nonneg ht (hy i))

private theorem tig_sub : orthant d ⊆ closedOrthant d := fun _ hz i => (hz i).le

private theorem tig_uniq : UniqueDiffOn ℝ (closedOrthant d) :=
  uniqueDiffOn_convex tig_convex ⟨fun _ => 1, mem_interior_iff_mem_nhds.2
    (mem_of_superset (tig_nhds fun _ => one_pos) tig_sub)⟩

private theorem tig_cpt (R : ℝ) : IsCompact (closedOrthant d ∩ Metric.closedBall 0 R) :=
  (isCompact_closedBall _ _).inter_left tig_closed

/-- Derivatives of a function of class `C ^ 2` up to the boundary are bounded on bounded sets. -/
private theorem tig_bdd {v : E d → ℝ} (hv : ContDiffOn ℝ 2 v (closedOrthant d)) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ orthant d, ‖z‖ ≤ R → ∀ i,
      |pd i v z| ≤ C ∧ |pd i (pd i v) z| ≤ C := by
  have key : ∀ i, ∃ C : ℝ, ∀ z ∈ orthant d, ‖z‖ ≤ R →
      |pd i v z| ≤ C ∧ |pd i (pd i v) z| ≤ C := by
    intro i
    set D : E d → ℝ := fun y => fderivWithin ℝ v (closedOrthant d) y (Pi.single i 1)
    have hD : ContDiffOn ℝ 1 D (closedOrthant d) :=
      (hv.fderivWithin tig_uniq (by norm_num)).clm_apply contDiffOn_const
    have hD2 : ContinuousOn (fun y => fderivWithin ℝ D (closedOrthant d) y (Pi.single i 1))
        (closedOrthant d) :=
      (hD.continuousOn_fderivWithin tig_uniq le_rfl).clm_apply continuousOn_const
    obtain ⟨C1, h1⟩ := (tig_cpt R).exists_bound_of_continuousOn
      (hD.continuousOn.mono inter_subset_left)
    obtain ⟨C2, h2⟩ := (tig_cpt R).exists_bound_of_continuousOn (hD2.mono inter_subset_left)
    have e1 : ∀ z ∈ orthant d, pd i v z = D z := fun z hz => by
      simp only [pd, D, fderivWithin_of_mem_nhds (mem_of_superset (tig_nhds hz) tig_sub)]
    refine ⟨max C1 C2, fun z hz hR => ?_⟩
    have hz' : z ∈ closedOrthant d ∩ Metric.closedBall 0 R := ⟨tig_sub hz, by simpa using hR⟩
    refine ⟨?_, ?_⟩
    · rw [e1 z hz]; exact (h1 z hz').trans (le_max_left _ _)
    · have := h2 z hz'
      rw [fderivWithin_of_mem_nhds (mem_of_superset (tig_nhds hz) tig_sub)] at this
      rw [(tig_pd_congr (Filter.eventually_of_mem (tig_nhds hz) e1) i).eq_of_nhds]
      exact this.trans (le_max_right _ _)
  choose C hC using key
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun z hz hR i => ?_⟩
  have h := (le_abs_self (C i)).trans
    (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  exact ⟨(hC i z hz hR).1.trans h, (hC i z hz hR).2.trans h⟩

end

section

/-! Tightness: time averages of the kernels bounded by a Lyapunov function. -/

variable {d : ℕ}

private theorem tig_pd_cd {f : E d → ℝ} {m n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f (orthant d))
    (hmn : m + 1 ≤ n) (i : Fin d) : ContDiffOn ℝ m (pd i f) (orthant d) :=
  (hf.fderiv_of_isOpen tig_open hmn).clm_apply contDiffOn_const

private theorem tig_LL_cont {c : E d → E d} (hc : ContDiffOn ℝ 1 c (orthant d)) {f : E d → ℝ}
    (hf : ContDiffOn ℝ 2 f (orthant d)) : ContinuousOn (LL c f) (orthant d) := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  have h1 := tig_pd_cd (m := 1) hf (by norm_num) i
  exact ((tig_pd_cd (m := 0) h1 (by norm_num) i).continuousOn.div_const 2).add
    ((continuousOn_pi.1 hc.continuousOn i).mul h1.continuousOn)

private theorem tig_box_open (α β : E d) : IsOpen (box α β) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

private theorem tig_box_Icc (α β : E d) : box α β ⊆ Icc α β := fun _ hx =>
  ⟨fun i => (hx i trivial).1.le, fun i => (hx i trivial).2.le⟩

private theorem tig_Icc_sub {α β : E d} (hα : ∀ i, 0 < α i) : Icc α β ⊆ orthant d := fun _ hx i =>
  (hα i).trans_le (hx.1 i)

section KDsec

variable {c : E d → E d} {p : ℝ → E d → Measure (E d)} {q : E d → E d → ℝ → E d → Measure (E d)}

private theorem tig_avg_box (K : KD d c p q) {α β x : E d} (hα : ∀ i, 0 < α i) (hx : x ∈ box α β)
    {f : E d → ℝ} (hf : ContDiffOn ℝ 2 f (orthant d)) {M C N : ℝ}
    (h0 : ∀ y ∈ orthant d, 0 ≤ f y ∧ f y ≤ M) (hC : 0 ≤ C) (hN : 0 < N) {B : Set (E d)}
    (hB : MeasurableSet B) (h1 : ∀ y ∈ orthant d, LL c f y ≤ C)
    (h2 : ∀ y ∈ orthant d, y ∈ B → LL c f y ≤ C - N) :
    ∫⁻ s in Icc (0 : ℝ) 1, q α β s x B ≤ ENNReal.ofReal ((M + C) / N) := by
  classical
  have hsub := tig_Icc_sub (β := β) hα
  have hle : ∀ s, q α β s x univ ≤ 1 := fun s => (K.q_le α β hα s x univ).trans (K.p_le s x)
  let Q : ProbabilityTheory.Kernel ℝ (E d) :=
    ⟨fun s => q α β s x, (K.q_meas α β).comp (measurable_id.prodMk measurable_const)⟩
  have : ProbabilityTheory.IsFiniteKernel Q := ⟨⟨1, ENNReal.one_lt_top, hle⟩⟩
  have hfin : ∀ s, IsFiniteMeasure (q α β s x) := fun s => ⟨(hle s).trans_lt ENNReal.one_lt_top⟩
  set g : E d → ℝ := (box α β).indicator (LL c f)
  have hcont := tig_LL_cont K.c_smooth hf
  have hgm : Measurable g := by
    rw [show g = (box α β).piecewise (LL c f) 0 from (piecewise_eq_indicator).symm]
    exact (hcont.mono ((tig_box_Icc α β).trans hsub)).measurable_piecewise
      continuousOn_const (tig_box_open α β).measurableSet
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := α) (b := β)).exists_bound_of_continuousOn
    (hcont.mono hsub)
  have hgD : ∀ y, ‖g y‖ ≤ |D| := fun y => by
    by_cases hy : y ∈ box α β
    · simpa [g, hy] using (hD y (tig_box_Icc α β hy)).trans (le_abs_self D)
    · simp [g, hy]
  have hae : ∀ s, ∀ᵐ y ∂q α β s x, y ∈ box α β := fun s => K.q_supp α β s x
  have hgi : ∀ s, Integrable g (q α β s x) := fun s =>
    .of_bound hgm.aestronglyMeasurable |D| (.of_forall hgD)
  have hLg : ∀ s, ∫ y, LL c f y ∂q α β s x = ∫ y, g y ∂q α β s x := fun s =>
    integral_congr_ae ((hae s).mono fun y hy => by simp [g, hy])
  have hpm : Measurable fun s => ∫ y, g y ∂q α β s x :=
    (hgm.stronglyMeasurable.integral_kernel (κ := Q)).measurable
  have hBm : Measurable fun s => q α β s x B := Q.measurable_coe hB
  have hle1 : ∀ s, (q α β s x).real univ ≤ 1 := fun s =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle s)
  have hBi : IntervalIntegrable (fun s => (q α β s x).real B) volume 0 1 := by
    rw [intervalIntegrable_iff]
    exact Measure.integrableOn_of_bounded (M := 1) (by simp)
      hBm.ennreal_toReal.aestronglyMeasurable (.of_forall fun s => by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (subset_univ B)).trans (hle1 s))
  have hpi : IntervalIntegrable (fun s => ∫ y, g y ∂q α β s x) volume 0 1 := by
    rw [intervalIntegrable_iff]
    exact Measure.integrableOn_of_bounded (M := |D|) (by simp)
      hpm.aestronglyMeasurable (.of_forall fun s => (norm_integral_le_of_norm_le_const
        (.of_forall hgD)).trans (mul_le_of_le_one_right (abs_nonneg D) (hle1 s)))
  have hpt : ∀ s, ∫ y, g y ∂q α β s x ≤ C - N * (q α β s x).real B := fun s => by
    have hi : Integrable (B.indicator fun _ => N) (q α β s x) :=
      (integrable_const N).indicator hB
    calc ∫ y, g y ∂q α β s x ≤ ∫ y, (C - B.indicator (fun _ => N) y) ∂q α β s x := by
          refine integral_mono_ae (hgi s) ((integrable_const C).sub hi)
            ((hae s).mono fun y hy => ?_)
          have hy' := hsub (tig_box_Icc α β hy)
          by_cases hyB : y ∈ B
          · simpa [g, hy, hyB] using h2 y hy' hyB
          · simpa [g, hy, hyB] using h1 y hy'
      _ = (q α β s x).real univ * C - (q α β s x).real B * N := by
          rw [integral_sub (integrable_const C) hi, integral_indicator_const _ hB]
          simp
      _ ≤ C - N * (q α β s x).real B := by nlinarith [hle1 s]
  have hF := K.q_fwd α β hα x hx f hf (fun y hy => (h0 y (hsub
    (closure_minimal (tig_box_Icc α β) isClosed_Icc (frontier_subset_closure hy)))).1)
    0 1 le_rfl zero_le_one
  rw [K.q_zero α β hα x hx, integral_dirac] at hF
  simp only [hLg] at hF
  have hI := intervalIntegral.integral_mono_on (zero_le_one' ℝ) hpi
    (intervalIntegrable_const.sub (hBi.const_mul N)) fun s _ => hpt s
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hBi.const_mul N),
    intervalIntegral.integral_const_mul] at hI
  have hpos : 0 ≤ ∫ y, f y ∂q α β 1 x := integral_nonneg_of_ae
    ((hae 1).mono fun y hy => (h0 y (hsub (tig_box_Icc α β hy))).1)
  have hfx := (h0 x (hsub (tig_box_Icc α β hx))).2
  have hfin2 : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), q α β s x B < ⊤ :=
    .of_forall fun s => measure_lt_top _ _
  have hne : ∫⁻ s in Icc (0 : ℝ) 1, q α β s x B ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ s in Icc (0 : ℝ) 1, 1) (by simp) ?_
    exact lintegral_mono fun s => (measure_mono (subset_univ B)).trans (hle s)
  rw [← ENNReal.ofReal_toReal hne, ← integral_toReal hBm.aemeasurable hfin2]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hN).2 ?_)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul, measureReal_def] at hI
  linarith

private theorem tig_avg (K : KD d c p q) {x : E d} (hx : x ∈ orthant d)
    {f : E d → ℝ} (hf : ContDiffOn ℝ 2 f (orthant d)) {M C N : ℝ}
    (h0 : ∀ y ∈ orthant d, 0 ≤ f y ∧ f y ≤ M) (hC : 0 ≤ C) (hN : 0 < N) {B : Set (E d)}
    (hB : MeasurableSet B) (h1 : ∀ y ∈ orthant d, LL c f y ≤ C)
    (h2 : ∀ y ∈ orthant d, y ∈ B → LL c f y ≤ C - N) :
    ∫⁻ s in Icc (0 : ℝ) 1, p s x B ≤ ENNReal.ofReal ((M + C) / N) := by
  have hev : ∀ᶠ n : ℕ in atTop, x ∈ box (lo d n) (hi d n) := by
    have : ∀ᶠ n : ℕ in atTop, ∀ i, x i ∈ Ioo ((1 / 2 : ℝ) ^ n) ((2 : ℝ) ^ n) :=
      eventually_all.2 fun i => ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num)).eventually_lt_const (hx i)).and
        ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop _)
    exact this.mono fun n hn i _ => hn i
  calc ∫⁻ s in Icc (0 : ℝ) 1, p s x B
      = ∫⁻ s in Icc (0 : ℝ) 1, liminf (fun n : ℕ => q (lo d n) (hi d n) s x B) atTop :=
        lintegral_congr fun s => ((K.q_exh s x hx B hB).liminf_eq).symm
    _ ≤ liminf (fun n : ℕ => ∫⁻ s in Icc (0 : ℝ) 1, q (lo d n) (hi d n) s x B) atTop :=
        lintegral_liminf_le fun n => (Measure.measurable_coe hB).comp
          ((K.q_meas _ _).comp (measurable_id.prodMk measurable_const))
    _ ≤ ENNReal.ofReal ((M + C) / N) := by
        refine liminf_le_of_frequently_le' (hev.mono fun n hn => ?_).frequently
        exact tig_avg_box K (fun i => by simp only [lo]; positivity) hn hf h0 hC hN hB h1 h2

end KDsec

/-- The averaging estimate for a Lyapunov function in the original coordinates. -/
private theorem tig_avg_z {a : Fin d → ℝ → ℝ} {b : E d → E d} (hH1 : DiffusionHypotheses d a)
    {p : ℝ → E d → Measure (E d)} {q : E d → E d → ℝ → E d → Measure (E d)}
    (K : KD d (drift a b) p q) {W : E d → ℝ} (hW : ContDiffOn ℝ 2 W (orthant d)) {M C N : ℝ}
    (h0 : ∀ z ∈ orthant d, 0 ≤ W z ∧ W z ≤ M) (hC : 0 ≤ C) (hN : 0 < N) {B : Set (E d)}
    (hB : IsOpen B) (h1 : ∀ z ∈ orthant d, gen a b W z ≤ C)
    (h2 : ∀ z ∈ orthant d, z ∈ B → gen a b W z ≤ C - N) {x : E d} (hx : x ∈ orthant d) :
    ∫⁻ s in Icc (0 : ℝ) 1, p s x (orthant d ∩ Phi a ⁻¹' B) ≤ ENNReal.ofReal ((M + C) / N) := by
  obtain ⟨P1, P2, -, P4⟩ := Psi_props hH1
  have hf : ContDiffOn ℝ 2 (W ∘ Phi a) (orthant d) := hW.comp P4 fun x hx => (P2 x hx).1
  have key : ∀ y ∈ orthant d, LL (drift a b) (W ∘ Phi a) y = gen a b W (Phi a y) := by
    intro y hy
    have hz := (P2 y hy).1
    have h := gen_comp (b := b) hH1 hf hz
    rw [(P2 y hy).2] at h
    rw [← h]
    exact tig_gen_congr (eventually_of_mem (tig_nhds hz) fun w hw => by
      simp only [Function.comp_apply, (P1 w hw).2])
  refine tig_avg K hx hf (fun y hy => h0 _ (P2 y hy).1) hC hN
    (P4.continuousOn.isOpen_inter_preimage tig_open hB).measurableSet
    (fun y hy => ?_) fun y hy hyB => ?_
  · rw [key y hy]; exact h1 _ (P2 y hy).1
  · rw [key y hy]; exact h2 _ (P2 y hy).1 hyB.2

end

section

/-! Tightness: the two Lyapunov functions and the conclusion. -/

variable {d : ℕ}

private theorem tig_inf {s : Set (E d)} {P : E d → Prop} (h : ∀ᶠ z in spatialInfinity d s, P z) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ s, R < ‖z‖ → P z := by
  rw [spatialInfinity, eventually_inf_principal, eventually_comap] at h
  obtain ⟨R, hR⟩ := eventually_atTop.1 h
  exact ⟨max R 1, by positivity, fun z hz hz' =>
    hR ‖z‖ ((le_max_left _ _).trans hz'.le) z rfl hz⟩

private theorem tig_le_norm {z : E d} {R : ℝ} (h : ‖z‖ ≤ R) (i : Fin d) : z i ≤ R :=
  ((le_abs_self _).trans (norm_le_pi_norm z i)).trans h

/-- On bounded sets the coefficients are at most linear in the distance to the faces. -/
private theorem tig_ab {a : Fin d → ℝ → ℝ} {b : E d → E d} (hH1 : DiffusionHypotheses d a)
    (hH2 : DriftHypotheses d b) (R : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ orthant d, ‖z‖ ≤ R → ∀ i,
      a i (z i) ≤ K * z i ∧ |b z i| ≤ K * z i := by
  have ha : ∀ i, ∃ K : ℝ≥0, LipschitzOnWith K (a i) (Icc 0 R) := fun i =>
    ((hH1 i).1.mono Icc_subset_Ici_self).exists_lipschitzOnWith (by norm_num) (convex_Icc 0 R)
      isCompact_Icc
  have hb : ∀ i, ∃ K : ℝ≥0, LipschitzOnWith K (fun z => b z i)
      (closedOrthant d ∩ Metric.closedBall 0 R) := fun i =>
    ((hH2.1 i).mono inter_subset_left).exists_lipschitzOnWith (by norm_num)
      (tig_convex.inter (convex_closedBall _ _)) (tig_cpt R)
  choose A hA using ha
  choose B hB using hb
  refine ⟨∑ i, ((A i : ℝ) + B i), Finset.sum_nonneg fun _ _ => by positivity,
    fun z hz hR i => ?_⟩
  have hs : (A i : ℝ) + B i ≤ ∑ i, ((A i : ℝ) + B i) :=
    Finset.single_le_sum (f := fun i => (A i : ℝ) + B i) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  have hzi := hz i
  have hAi := (A i).2
  have hBi := (B i).2
  constructor
  · have h := (hA i).dist_le_mul (z i) ⟨hzi.le, tig_le_norm hR i⟩ 0
      ⟨le_rfl, hzi.le.trans (tig_le_norm hR i)⟩
    rw [Real.dist_eq, Real.dist_eq, (hH1 i).2.1, sub_zero, sub_zero, abs_of_pos hzi] at h
    exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right hBi).trans hs) hzi.le))
  · have hu : Function.update z i 0 ∈ closedOrthant d := fun j => by
      by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using (hz j).le
    have hu' : ‖Function.update z i 0‖ ≤ R := by
      refine (pi_norm_le_iff_of_nonneg ((norm_nonneg z).trans hR)).2 fun j => ?_
      by_cases hj : j = i
      · subst hj; simpa using (norm_nonneg z).trans hR
      · simpa [hj] using (norm_le_pi_norm z j).trans hR
    have h := (hB i).dist_le_mul z ⟨tig_sub hz, by simpa using hR⟩ _ ⟨hu, by simpa using hu'⟩
    have hd : dist z (Function.update z i 0) ≤ z i := by
      refine (dist_pi_le_iff hzi.le).2 fun j => ?_
      by_cases hj : j = i
      · subst hj; simp [abs_of_pos hzi]
      · simpa [hj] using hzi.le
    rw [hH2.2 _ hu i (by simp), Real.dist_eq, sub_zero] at h
    exact h.trans (mul_le_mul ((le_add_of_nonneg_left hAi).trans hs) hd dist_nonneg
      (hBi.trans ((le_add_of_nonneg_left hAi).trans hs)))

private theorem tig_alow {a : Fin d → ℝ → ℝ} (hH1 : DiffusionHypotheses d a) :
    ∃ k η : ℝ, 0 < k ∧ 0 < η ∧ ∀ i s, 0 < s → s < η → k * s ≤ a i s := by
  have h : ∀ i, ∀ᶠ k in 𝓝[>] (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ), k * s ≤ a i s := by
    intro i
    obtain ⟨h1, h2, h3, -⟩ := hH1 i
    have hd := (h1.differentiableOn (by norm_num) 0 self_mem_Ici).hasDerivWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hd
    filter_upwards [Ioo_mem_nhdsGT h3] with k hk
    filter_upwards [hd.eventually_const_lt hk.2, self_mem_nhdsWithin] with s hs hs0
    rw [slope_def_field, h2, sub_zero, sub_zero, lt_div_iff₀ hs0] at hs
    exact hs.le
  obtain ⟨k, hk, hk0⟩ := ((eventually_all.2 h).and self_mem_nhdsWithin).exists
  obtain ⟨η, hη, hη'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_all.2 hk)
  exact ⟨k, η, hk0, hη, fun i s h0 h1 => hη' ⟨h0, h1⟩ i⟩

private theorem tig_gen_bdd {a : Fin d → ℝ → ℝ} {b : E d → E d} (hH1 : DiffusionHypotheses d a)
    (hH2 : DriftHypotheses d b) {u : E d → ℝ} (hu : ContDiffOn ℝ 2 u (closedOrthant d))
    (R : ℝ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ z ∈ orthant d, ‖z‖ ≤ R → gen a b u z ≤ D := by
  obtain ⟨K, hK, h1⟩ := tig_ab hH1 hH2 R
  obtain ⟨C, hC, h2⟩ := tig_bdd hu R
  refine ⟨∑ _i : Fin d, (K * |R| * C + K * |R| * C / 2),
    Finset.sum_nonneg fun _ _ => by positivity, fun z hz hR => Finset.sum_le_sum fun i _ => ?_⟩
  have hzi : z i ≤ |R| := (tig_le_norm hR i).trans (le_abs_self R)
  have hKz : K * z i ≤ K * |R| := mul_le_mul_of_nonneg_left hzi hK
  have ha0 := ((hH1 i).2.2.2.1 (z i) (hz i)).le
  refine add_le_add ?_ (div_le_div_of_nonneg_right ?_ zero_le_two)
  · exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul ((h1 z hz hR i).2.trans hKz) (h2 z hz hR i).1 (abs_nonneg _) (by positivity))
  · exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h2 z hz hR i).2) ha0 |>.trans
      (mul_le_mul_of_nonneg_right ((h1 z hz hR i).1.trans hKz) hC)

private theorem tig_low {V : E d → ℝ} (h1 : ContinuousOn V (closedOrthant d))
    (h2 : ∀ z ∈ closedOrthant d, 0 < V z)
    (h3 : Tendsto V (spatialInfinity d (closedOrthant d)) atTop) :
    ∃ v : ℝ, 0 < v ∧ ∀ z ∈ closedOrthant d, v ≤ V z := by
  obtain ⟨R, hR, h⟩ := tig_inf (h3.eventually_ge_atTop 1)
  obtain ⟨z₀, hz₀, hm⟩ := (tig_cpt (d := d) R).exists_isMinOn
    ⟨0, fun _ => le_rfl, by simpa using hR.le⟩ (h1.mono inter_subset_left)
  refine ⟨min 1 (V z₀), lt_min one_pos (h2 _ hz₀.1), fun z hz => ?_⟩
  rcases le_or_gt ‖z‖ R with hz' | hz'
  · exact (min_le_right _ _).trans (hm ⟨hz, by simpa using hz'⟩)
  · exact (min_le_left _ _).trans (h z hz hz')

/-- A bounded function whose generator tends to minus infinity at spatial infinity. -/
private theorem tig_W1 {a : Fin d → ℝ → ℝ} {b : E d → E d} {V : E d → ℝ}
    (hH1 : DiffusionHypotheses d a) (hH2 : DriftHypotheses d b)
    (hH3 : LyapunovHypotheses d a b V) (hH4 : ComingDownFromInfinityHypotheses d a b V) :
    ∃ (W : E d → ℝ) (M C : ℝ), 0 ≤ M ∧ 0 ≤ C ∧ ContDiffOn ℝ 2 W (orthant d) ∧
      (∀ z ∈ orthant d, 0 ≤ W z ∧ W z ≤ M) ∧ (∀ z ∈ orthant d, gen a b W z ≤ C) ∧
      ∀ N : ℝ, ∃ R : ℝ, ∀ z ∈ orthant d, R < ‖z‖ → gen a b W z ≤ C - N := by
  obtain ⟨hV, hVpos, hVinf, -⟩ := hH3
  obtain ⟨C4, γ, Rs, hC4, hγ, hRs, -, h4⟩ := hH4
  obtain ⟨v, hv, hvV⟩ := tig_low hV.continuousOn hVpos hVinf
  obtain ⟨D, hD, hgen⟩ := tig_gen_bdd (a := a) hH1 hH2 hV Rs
  have hV' := hV.mono tig_sub
  have hp : ∀ z ∈ orthant d, 0 < V z := fun z hz => hVpos z (tig_sub hz)
  set g := γ / 2 with hg
  have hg0 : 0 < g := by positivity
  have hW : ∀ z ∈ orthant d, gen a b (fun y => v ^ (-g) - V y ^ (-g)) z ≤
      g * V z ^ (-g - 1) * gen a b V z := fun z hz => by
    have h := tig_gen_comp (a := a) (b := b) (F := fun s => v ^ (-g) - s ^ (-g))
      (F1 := fun s => g * s ^ (-g - 1)) (F2 := fun s => g * ((-g - 1) * s ^ (-g - 1 - 1))) hV'
      (fun y hy => by
        have := (Real.hasDerivAt_rpow_const (p := -g) (Or.inl (hp y hy).ne')).const_sub (v ^ (-g))
        convert this using 1
        ring)
      (fun y hy => (Real.hasDerivAt_rpow_const (Or.inl (hp y hy).ne')).const_mul g) hz
    rw [h]
    have hs : 0 ≤ ∑ i, a i (z i) * pd i V z ^ 2 := Finset.sum_nonneg fun i _ =>
      mul_nonneg ((hH1 i).2.2.2.1 (z i) (hz i)).le (sq_nonneg _)
    have hr := Real.rpow_pos_of_pos (hp z hz) (-g - 1 - 1)
    have : g * ((-g - 1) * V z ^ (-g - 1 - 1)) / 2 * ∑ i, a i (z i) * pd i V z ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_pos hg0 hr]) hs
    linarith
  have hfar : ∀ z ∈ orthant d, z ∉ positiveBox d Rs →
      g * V z ^ (-g - 1) * gen a b V z ≤ -(g * C4 * V z ^ g) := fun z hz hz' => by
    have h : gen a b V z ≤ -C4 * V z ^ (γ + 1) := by
      refine le_trans (le_of_eq ?_) (h4 z hz hz')
      simp only [gen, driftDerivative, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [(cd_eq hV' i hz).1, (cd_eq hV' i hz).2, add_comm]
    have hr := Real.rpow_pos_of_pos (hp z hz) (-g - 1)
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
    rw [show V z ^ g = V z ^ (-g - 1) * V z ^ (γ + 1) by
      rw [← Real.rpow_add (hp z hz)]; congr 1; rw [hg]; ring]
    ring
  refine ⟨fun y => v ^ (-g) - V y ^ (-g), v ^ (-g), g * v ^ (-g - 1) * D, by positivity,
    by positivity, contDiffOn_const.sub (hV'.rpow_const_of_ne fun z hz => (hp z hz).ne'),
    fun z hz => ⟨sub_nonneg.2 (Real.rpow_le_rpow_of_nonpos hv (hvV z (tig_sub hz)) (by linarith)),
      sub_le_self _ (Real.rpow_nonneg (hp z hz).le _)⟩, fun z hz => (hW z hz).trans ?_,
    fun N => ?_⟩
  · by_cases hz' : z ∈ positiveBox d Rs
    · have hn : ‖z‖ ≤ Rs := (pi_norm_le_iff_of_nonneg hRs.le).2 fun i => by
        rw [Real.norm_of_nonneg (hz i).le]; exact (hz' i).2.le
      have h1 := Real.rpow_le_rpow_of_nonpos hv (hvV z (tig_sub hz)) (z := -g - 1) (by linarith)
      have h2 := Real.rpow_pos_of_pos (hp z hz) (-g - 1)
      exact (mul_le_mul_of_nonneg_left (hgen z hz hn) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hg0.le) hD)
    · refine (hfar z hz hz').trans ((neg_nonpos.2 ?_).trans (by positivity))
      have := Real.rpow_pos_of_pos (hp z hz) g
      positivity
  · obtain ⟨R, hR, h⟩ := tig_inf (((tendsto_rpow_atTop hg0).comp hVinf).eventually_ge_atTop
      (N / (g * C4)))
    refine ⟨max R Rs, fun z hz hz' => ?_⟩
    have h1 := h z (tig_sub hz) ((le_max_left _ _).trans_lt hz')
    have h2 : z ∉ positiveBox d Rs := fun hb => by
      refine absurd ((le_max_right R _).trans_lt hz') (not_lt.2 ?_)
      exact (pi_norm_le_iff_of_nonneg hRs.le).2 fun i => by
        rw [Real.norm_of_nonneg (hz i).le]; exact (hb i).2.le
    rw [Function.comp_apply, div_le_iff₀ (by positivity)] at h1
    have h3 : 0 ≤ g * v ^ (-g - 1) * D := by positivity
    linarith [hW z hz, hfar z hz h2]

end

section

/-! Tightness: the boundary layer and the conclusion. -/

variable {d : ℕ}

private theorem tig_sqrt2 {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => 1 / (2 * √s)) (-(1 / (4 * (s * √s)))) s := by
  have h0 := Real.sqrt_pos.2 hs
  have h := ((Real.hasDerivAt_sqrt hs.ne').const_mul 2).fun_inv (by positivity)
  simp only [one_div] at h ⊢
  convert h using 1
  rw [mul_pow, Real.sq_sqrt hs.le]
  field_simp
  norm_num

/-- A bounded function whose generator tends to minus infinity at the faces, locally. -/
private theorem tig_W2 {a : Fin d → ℝ → ℝ} {b : E d → E d}
    (hH1 : DiffusionHypotheses d a) (hH2 : DriftHypotheses d b) (R : ℝ) :
    ∃ (W : E d → ℝ) (M C : ℝ), 0 ≤ M ∧ 0 ≤ C ∧ ContDiffOn ℝ 2 W (orthant d) ∧
      (∀ z ∈ orthant d, 0 ≤ W z ∧ W z ≤ M) ∧ (∀ z ∈ orthant d, gen a b W z ≤ C) ∧
      ∀ N : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ orthant d, ‖z‖ < R → (∃ i, z i < δ) →
        gen a b W z ≤ C - N := by
  let χ : ContDiffBump (0 : E d) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  set r := |R| + 2 with hr
  have hr0 : 0 < r := by positivity
  have hχ : ContDiff ℝ 2 χ := χ.contDiff
  obtain ⟨K, hK, hab⟩ := tig_ab hH1 hH2 r
  obtain ⟨k, η, hk, hη, hlow⟩ := tig_alow hH1
  obtain ⟨D, hD, hgen⟩ := tig_gen_bdd (a := a) hH1 hH2 hχ.contDiffOn r
  obtain ⟨G, hG, hbd⟩ := tig_bdd (d := d) hχ.contDiffOn r
  let S : E d → ℝ := fun y => ∑ j, √(y j)
  have hS : ContDiffOn ℝ 2 S (orthant d) := ContDiffOn.sum fun j _ =>
    (contDiff_apply ℝ (fun _ : Fin d => ℝ) j).contDiffOn.sqrt fun z hz => (hz j).ne'
  have hsq : ∀ z ∈ orthant d, ‖z‖ ≤ r → ∀ i, √(z i) ≤ 1 + r := fun z hz hz' i => by
    have h1 := Real.sq_sqrt (hz i).le
    have h2 := tig_le_norm hz' i
    nlinarith [sq_nonneg (√(z i) - 1), Real.sqrt_nonneg (z i)]
  set M := ∑ _j : Fin d, (1 + r) with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => by positivity
  have hS0 : ∀ z, 0 ≤ S z := fun z => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hSM : ∀ z ∈ orthant d, ‖z‖ ≤ r → S z ≤ M := fun z hz hz' =>
    Finset.sum_le_sum fun i _ => hsq z hz hz' i
  have hS1 : ∀ z ∈ orthant d, ∀ i, pd i S z = 1 / (2 * √(z i)) := fun z hz i =>
    tig_pd_sum (h' := fun s => 1 / (2 * √s)) (fun j => Real.hasDerivAt_sqrt (hz j).ne') i
  have hS2 : ∀ z ∈ orthant d, ∀ i, pd i (pd i S) z = -(1 / (4 * (z i * √(z i)))) :=
    fun z hz i => by
      rw [(tig_pd_congr (eventually_of_mem (tig_nhds hz) fun y hy => hS1 y hy i) i).eq_of_nhds]
      exact tig_pd_coord (h := fun s => 1 / (2 * √s)) i (tig_sqrt2 (hz i))
  set L := ∑ _j : Fin d, K * (1 + r) / 2 with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun _ _ => by positivity
  have hdiv : ∀ z ∈ orthant d, ‖z‖ ≤ r → ∀ i, K * z i * (1 / (2 * √(z i))) ≤ K * (1 + r) / 2 :=
    fun z hz hz' i => by
      have h0 := Real.sqrt_pos.2 (hz i)
      have : K * z i * (1 / (2 * √(z i))) = K * √(z i) / 2 := by
        nth_rw 1 [← Real.mul_self_sqrt (hz i).le]
        field_simp
      rw [this]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hsq z hz hz' i) hK) zero_le_two
  have hgS : ∀ z ∈ orthant d, ‖z‖ ≤ r →
      gen a b S z ≤ L - ∑ i, a i (z i) / (8 * (z i * √(z i))) := fun z hz hz' => by
    rw [hL, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hS1 z hz, hS2 z hz]
    have h0 := Real.sqrt_pos.2 (hz i)
    have h1 : b z i * (1 / (2 * √(z i))) ≤ K * z i * (1 / (2 * √(z i))) :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hab z hz hz' i).2) (by positivity)
    have h2 : a i (z i) * -(1 / (4 * (z i * √(z i)))) / 2 =
        -(a i (z i) / (8 * (z i * √(z i)))) := by
      ring
    linarith [hdiv z hz hz' i]
  have hterm : ∀ z ∈ orthant d, ∀ i, 0 ≤ a i (z i) / (8 * (z i * √(z i))) := fun z hz i =>
    div_nonneg ((hH1 i).2.2.2.1 (z i) (hz i)).le (by have := hz i; positivity)
  have hcross : ∀ z ∈ orthant d, ‖z‖ ≤ r →
      ∑ i, a i (z i) * (pd i χ z * pd i S z) ≤ G * L := fun z hz hz' => by
    rw [hL, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 := Real.sqrt_pos.2 (hz i)
    have h1 := (hH1 i).2.2.2.1 (z i) (hz i)
    rw [hS1 z hz]
    calc a i (z i) * (pd i χ z * (1 / (2 * √(z i))))
        ≤ a i (z i) * (G * (1 / (2 * √(z i)))) := by
          gcongr
          exact (le_abs_self _).trans (hbd z hz hz' i).1
      _ = G * (a i (z i) * (1 / (2 * √(z i)))) := by ring
      _ ≤ G * (K * z i * (1 / (2 * √(z i)))) := by
          gcongr
          exact (hab z hz hz' i).1
      _ ≤ G * (K * (1 + r) / 2) := mul_le_mul_of_nonneg_left (hdiv z hz hz' i) hG
  have hin : ∀ z ∈ orthant d, ‖z‖ ≤ r → gen a b (fun y => χ y * S y) z ≤
      χ z * (L - ∑ i, a i (z i) / (8 * (z i * √(z i)))) + M * D + G * L := fun z hz hz' => by
    rw [tig_gen_mul hχ.contDiffOn hS hz]
    have h1 := mul_le_mul_of_nonneg_left (hgS z hz hz') (χ.nonneg (x := z))
    have h2 := (mul_le_mul_of_nonneg_left (hgen z hz hz') (hS0 z)).trans
      (mul_le_mul_of_nonneg_right (hSM z hz hz') hD)
    linarith [hcross z hz hz']
  have hout : ∀ z, r < ‖z‖ → χ z = 0 := fun z hz => χ.zero_of_le_dist (by simpa using hz.le)
  refine ⟨fun y => χ y * S y, M, L + M * D + G * L, hM0, by positivity,
    hχ.contDiffOn.mul hS, fun z hz => ⟨mul_nonneg χ.nonneg (hS0 z), ?_⟩, fun z hz => ?_,
    fun N => ?_⟩
  · rcases le_or_gt ‖z‖ r with hz' | hz'
    · exact (mul_le_of_le_one_left (hS0 z) χ.le_one).trans (hSM z hz hz')
    · simpa only [hout z hz', zero_mul] using hM0
  · rcases le_or_gt ‖z‖ r with hz' | hz'
    · have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hterm z hz i
      have h2 : χ z * (L - ∑ i, a i (z i) / (8 * (z i * √(z i)))) ≤ L :=
        (mul_le_mul_of_nonneg_left (sub_le_self L h1) χ.nonneg).trans
          (mul_le_of_le_one_left hL0 χ.le_one)
      linarith [hin z hz hz']
    · have h : (fun y => χ y * S y) =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
        eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hz')
          fun y hy => by simp only [hout y hy, zero_mul]
      have h0 : gen a b (fun _ => (0 : ℝ)) z = 0 := by
        have : ∀ i : Fin d, pd i (fun _ : E d => (0 : ℝ)) = fun _ => 0 := fun i => by
          ext y; simp [pd]
        simp [gen, this]
      rw [tig_gen_congr h, h0]
      positivity
  · set N' := |N| + 1
    have hN' : 0 < N' := by positivity
    refine ⟨min η ((k / (8 * N')) ^ 2), by positivity, fun z hz hz' ⟨i, hi⟩ => ?_⟩
    have hzr : ‖z‖ ≤ r := by linarith [le_abs_self R]
    have h1 : χ z = 1 := χ.one_of_mem_closedBall (by
      have : ‖z‖ ≤ |R| + 1 := by linarith [le_abs_self R]
      simpa using this)
    have h0 := Real.sqrt_pos.2 (hz i)
    have h2 : √(z i) < k / (8 * N') :=
      (Real.sqrt_lt' (by positivity)).2 (hi.trans_le (min_le_right _ _))
    have h3 : N' ≤ a i (z i) / (8 * (z i * √(z i))) := by
      rw [lt_div_iff₀ (by positivity)] at h2
      rw [le_div_iff₀ (by have := hz i; positivity)]
      calc N' * (8 * (z i * √(z i))) = √(z i) * (8 * N') * z i := by ring
        _ ≤ k * z i := mul_le_mul_of_nonneg_right h2.le (hz i).le
        _ ≤ a i (z i) := hlow i _ (hz i) (hi.trans_le (min_le_left _ _))
    have h4 := Finset.single_le_sum (fun i _ => hterm z hz i) (Finset.mem_univ i)
    have h5 := hin z hz hzr
    rw [h1, one_mul] at h5
    linarith [le_abs_self N]

private theorem tight_of_H {a : Fin d → ℝ → ℝ} {b : E d → E d} {V : E d → ℝ}
    (hH1 : DiffusionHypotheses d a) (hH2 : DriftHypotheses d b)
    (hH3 : LyapunovHypotheses d a b V) (hH4 : ComingDownFromInfinityHypotheses d a b V)
    {p : ℝ → E d → Measure (E d)} {q : E d → E d → ℝ → E d → Measure (E d)}
    (K : KD d (drift a b) p q) : TightAvg p := by
  intro ε hε
  have key : ∀ M C : ℝ, 0 ≤ M → 0 ≤ C → 0 < (M + C) / (ε / 2) + 1 ∧
      (M + C) / ((M + C) / (ε / 2) + 1) ≤ ε / 2 := fun M C hM hC => by
    have h : 0 < (M + C) / (ε / 2) + 1 := by positivity
    refine ⟨h, (div_le_iff₀ h).2 ?_⟩
    rw [mul_add, mul_div_cancel₀ _ (by positivity)]
    linarith
  obtain ⟨W1, M1, C1, hM1, hC1, h1, h2, h3, h4⟩ := tig_W1 hH1 hH2 hH3 hH4
  obtain ⟨hN1, hε1⟩ := key M1 C1 hM1 hC1
  obtain ⟨R, hR⟩ := h4 ((M1 + C1) / (ε / 2) + 1)
  obtain ⟨W2, M2, C2, hM2, hC2, g1, g2, g3, g4⟩ := tig_W2 hH1 hH2 (R + 1)
  obtain ⟨hN2, hε2⟩ := key M2 C2 hM2 hC2
  obtain ⟨δ, hδ, hδ'⟩ := g4 ((M2 + C2) / (ε / 2) + 1)
  have o1 : IsOpen {z : E d | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have o2 : IsOpen ({z : E d | ‖z‖ < R + 1} ∩ ⋃ i, {z : E d | z i < δ}) :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_iUnion fun i => isOpen_lt (continuous_apply i) continuous_const)
  obtain ⟨-, P2, -, P4⟩ := Psi_props hH1
  refine ⟨fun i => psi (a i) δ, fun i => psi (a i) R, fun i => (psi_props hH1 i).2.2.2.1.mapsTo hδ,
    fun x hx => ?_⟩
  have e1 := tig_avg_z hH1 K h1 h2 hC1 hN1 o1 h3 (fun z hz hz' => hR z hz hz') hx
  have e2 := tig_avg_z hH1 K g1 g2 hC2 hN2 o2 g3
    (fun z hz hz' => hδ' z hz hz'.1 (mem_iUnion.1 hz'.2)) hx
  set B1 := orthant d ∩ Phi a ⁻¹' {z : E d | R < ‖z‖}
  set B2 := orthant d ∩ Phi a ⁻¹' ({z : E d | ‖z‖ < R + 1} ∩ ⋃ i, {z : E d | z i < δ})
  have hsub : (Icc (fun i => psi (a i) δ) fun i => psi (a i) R)ᶜ ⊆ (orthant d)ᶜ ∪ (B1 ∪ B2) := by
    intro y hy
    by_contra hc
    simp only [mem_union, not_or, mem_compl_iff, not_not] at hc
    obtain ⟨hyo, hy1, hy2⟩ := hc
    obtain ⟨hz, hy'⟩ := P2 y hyo
    have n1 : ‖Phi a y‖ ≤ R := not_lt.1 fun h => hy1 ⟨hyo, h⟩
    have n2 : ∀ i, δ ≤ Phi a y i := fun i => not_lt.1 fun h =>
      hy2 ⟨hyo, (by linarith : ‖Phi a y‖ < R + 1), mem_iUnion.2 ⟨i, h⟩⟩
    refine hy ⟨fun i => ?_, fun i => ?_⟩
    · rw [← hy']
      exact (psi_props hH1 i).2.2.1.monotoneOn hδ.le (hz i).le (n2 i)
    · have n3 := tig_le_norm n1 i
      rw [← hy']
      exact (psi_props hH1 i).2.2.1.monotoneOn (hz i).le ((hz i).le.trans n3) n3
  have hB1 : MeasurableSet B1 :=
    (P4.continuousOn.isOpen_inter_preimage tig_open o1).measurableSet
  calc ∫⁻ s in Icc (0 : ℝ) 1, p s x (Icc (fun i => psi (a i) δ) fun i => psi (a i) R)ᶜ
      ≤ ∫⁻ s in Icc (0 : ℝ) 1, (p s x B1 + p s x B2) := lintegral_mono fun s => by
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
        rw [K.p_supp, zero_add]
        exact measure_union_le _ _
    _ = (∫⁻ s in Icc (0 : ℝ) 1, p s x B1) + ∫⁻ s in Icc (0 : ℝ) 1, p s x B2 :=
        lintegral_add_left ((Measure.measurable_coe hB1).comp
          (K.p_meas.comp (measurable_id.prodMk measurable_const))) _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        add_le_add (e1.trans (ENNReal.ofReal_le_ofReal hε1))
          (e2.trans (ENNReal.ofReal_le_ofReal hε2))
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end

section

variable {d : ℕ}

private theorem coe_open : IsOpen (orthant d) := by
  have : orthant d = Set.pi univ fun _ => Ioi 0 := by ext; simp [orthant]
  rw [this]; exact isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi

private theorem coe_cO : closedOrthant d = Set.pi univ fun _ => Ici 0 := by
  ext; simp only [closedOrthant, mem_ofPred_eq, Set.mem_pi, mem_univ, true_imp_iff, mem_Ici]

private theorem coe_closed : IsClosed (closedOrthant d) := by
  rw [coe_cO]; exact isClosed_set_pi fun _ _ => isClosed_Ici

private theorem coe_subO {z : E d} (hz : z ∈ orthant d) : z ∈ closedOrthant d := fun i => (hz i).le

private theorem coe_nhds {z : E d} (hz : z ∈ orthant d) : closedOrthant d ∈ 𝓝 z :=
  mem_of_superset (coe_open.mem_nhds hz) fun _ => coe_subO

private theorem coe_uniq : UniqueDiffOn ℝ (closedOrthant d) := by
  rw [coe_cO]; exact UniqueDiffOn.univ_pi fun _ => uniqueDiffOn_Ici 0

/-- One-sided coordinate derivative, continuous up to the faces. -/
private def coe_D (f : E d → ℝ) (i : Fin d) (z : E d) : ℝ :=
  fderivWithin ℝ f (closedOrthant d) z (Pi.single i 1)

private theorem coe_line {f : E d → ℝ} {x : E d} (hf : DifferentiableAt ℝ f x) (i : Fin d) :
    HasDerivAt (fun t => f (Function.update x i t)) (pd i f x) (x i) := by
  have h : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact hf.hasFDerivAt
  exact h.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))

private theorem coe_cd {f : E d → ℝ} {z : E d} (hz : z ∈ orthant d) (hf : DifferentiableAt ℝ f z)
    (i : Fin d) : coordinateDerivative d f i z = pd i f z ∧ coe_D f i z = pd i f z := by
  constructor
  · rw [coordinateDerivative, lineDerivWithin_of_mem_nhds (coe_nhds hz), hf.lineDeriv_eq_fderiv,
      pd]
  · rw [coe_D, fderivWithin_of_mem_nhds (coe_nhds hz), pd]

private theorem coe_diff {n : WithTop ℕ∞} (hn : 1 ≤ n) {f : E d → ℝ}
    (hf : ContDiffOn ℝ n f (closedOrthant d))
    {z : E d} (hz : z ∈ orthant d) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt (coe_nhds hz)).differentiableAt (by positivity)

private theorem coe_Dcont {n : WithTop ℕ∞} (hn : 1 ≤ n) {f : E d → ℝ}
    (hf : ContDiffOn ℝ n f (closedOrthant d)) (i : Fin d) :
    ContinuousOn (coe_D f i) (closedOrthant d) :=
  (hf.continuousOn_fderivWithin coe_uniq hn).clm_apply continuousOn_const

/-- Regularity of a diffusion coefficient on the open half line. -/
private theorem coe_a {A : ℝ → ℝ} (hA : ContDiffOn ℝ 2 A (Ici 0)) {s : ℝ} (hs : 0 < s) :
    HasDerivAt A (deriv A s) s ∧ HasDerivAt (deriv A) (deriv (deriv A) s) s ∧
    derivWithin A (Ici 0) s = deriv A s ∧
    derivWithin (derivWithin A (Ici 0)) (Ici 0) s = deriv (deriv A) s := by
  have hO : ContDiffOn ℝ 2 A (Ioi 0) := hA.mono Ioi_subset_Ici_self
  have h1 : ContDiffAt ℝ 2 A s := hO.contDiffAt (Ioi_mem_nhds hs)
  have h2 : ContDiffOn ℝ 1 (deriv A) (Ioi 0) := hO.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have h3 : derivWithin A (Ici 0) =ᶠ[𝓝 s] deriv A := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact derivWithin_of_mem_nhds (Ici_mem_nhds ht)
  refine ⟨(h1.differentiableAt (by norm_num)).hasDerivAt,
    ((h2.contDiffAt (Ioi_mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt,
    h3.eq_of_nhds, ?_⟩
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hs), h3.deriv_eq]

/-- The weight. -/
private def coe_Th (a : Fin d → ℝ → ℝ) (V : E d → ℝ) (θ : ℝ) (x : E d) : ℝ :=
  (∑ j, Real.log (a j (Phi a x j))) / 4 + θ * V (Phi a x)

private theorem coe_Phi_update (a : Fin d → ℝ → ℝ) (x : E d) (i : Fin d) (t : ℝ) :
    Phi a (Function.update x i t) = Function.update (Phi a x) i (phi (a i) t) := by
  ext j; rcases eq_or_ne j i with rfl | h <;> simp [Phi, *]

private theorem coe_Th_smooth {a : Fin d → ℝ → ℝ} (h : DiffusionHypotheses d a) {V : E d → ℝ}
    (hV : ContDiffOn ℝ 2 V (closedOrthant d)) (θ : ℝ) :
    ContDiffOn ℝ 2 (coe_Th a V θ) (orthant d) := by
  obtain ⟨-, h2, -, h4⟩ := Psi_props h
  refine ContDiffOn.add (ContDiffOn.div_const (ContDiffOn.sum fun j _ => ?_) _)
    (contDiffOn_const.mul (hV.comp h4 fun x hx => coe_subO (h2 x hx).1))
  refine ContDiffOn.log (((h j).1.comp (contDiffOn_pi.1 h4 j)
    fun x hx => ((h2 x hx).1 j).le)) fun x hx => ?_
  exact ((h j).2.2.2.1 _ ((h2 x hx).1 j)).ne'

/-- Partial derivatives of the weight. -/
private theorem coe_pdTh {a : Fin d → ℝ → ℝ} (h : DiffusionHypotheses d a) {V : E d → ℝ}
    (hV : ContDiffOn ℝ 2 V (closedOrthant d)) (θ : ℝ) {x : E d} (hx : x ∈ orthant d) (i : Fin d) :
    pd i (coe_Th a V θ) x = √(a i (Phi a x i)) *
      (deriv (a i) (Phi a x i) / (4 * a i (Phi a x i)) + θ * pd i V (Phi a x)) := by
  obtain ⟨-, h2, -, -⟩ := Psi_props h
  obtain ⟨-, -, -, -, -, -, -, hp⟩ := psi_props h i
  have hz := (h2 x hx).1
  have hd := ((coe_Th_smooth h hV θ).contDiffAt (coe_open.mem_nhds hx)).differentiableAt
    (by norm_num)
  refine (coe_line hd i).unique ?_
  have hph := hp (x i) (hx i)
  have hV1 := (coe_line (coe_diff (by norm_num) hV hz) i).comp (x i) hph
  have hl : ∀ j ∈ Finset.univ, HasDerivAt
      (fun t => Real.log (a j (Function.update (Phi a x) i (phi (a i) t) j)))
      (if j = i then deriv (a i) (Phi a x i) * √(a i (Phi a x i)) / a i (Phi a x i) else 0)
      (x i) := by
    intro j _
    rcases eq_or_ne j i with rfl | hj
    · simp only [Function.update_self, ite_true]
      exact ((coe_a (h j).1 (hz j)).1.comp (x j) hph).log ((h j).2.2.2.1 _ (hz j)).ne'
    · simpa [hj] using hasDerivAt_const (x i) _
  have hs := ((HasDerivAt.fun_sum hl).div_const 4).add (hV1.const_mul θ)
  simp only [coe_Th, coe_Phi_update]
  refine hs.congr_deriv ?_
  rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)]
  have := (h i).2.2.2.1 _ (hz i)
  change _ + θ * (_ * √(a i (Phi a x i))) = _
  field_simp

/-- Diagonal derivatives of the drift. -/
private theorem coe_pddrift {a : Fin d → ℝ → ℝ} (h : DiffusionHypotheses d a) {b : E d → E d}
    (hb : DriftHypotheses d b) {x : E d} (hx : x ∈ orthant d) (i : Fin d) :
    pd i (fun y => drift a b y i) x = pd i (fun y => b y i) (Phi a x) -
      b (Phi a x) i * deriv (a i) (Phi a x i) / (2 * a i (Phi a x i)) -
      deriv (deriv (a i)) (Phi a x i) / 4 +
      deriv (a i) (Phi a x i) ^ 2 / (8 * a i (Phi a x i)) := by
  obtain ⟨-, h2, -, -⟩ := Psi_props h
  obtain ⟨-, -, -, -, -, -, -, hp⟩ := psi_props h i
  have hz := (h2 x hx).1
  have hd := (contDiffOn_pi.1 (drift_smooth h hb) i |>.contDiffAt
    (coe_open.mem_nhds hx)).differentiableAt (by norm_num)
  refine (coe_line hd i).unique ?_
  have hph := hp (x i) (hx i)
  have hA := (h i).2.2.2.1 _ (hz i)
  have hs := Real.sqrt_pos.2 hA
  have hq := Real.sq_sqrt hA.le
  obtain ⟨h1, h1', -, -⟩ := coe_a (h i).1 (hz i)
  have hr := (h1.comp (x i) hph).sqrt hA.ne'
  have hb1 := (coe_line (coe_diff le_rfl (hb.1 i) hz) i).comp (x i) hph
  have hs1 := (hb1.div hr hs.ne').sub ((h1'.comp (x i) hph).div (hr.const_mul 4)
    (mul_pos four_pos hs).ne')
  simp only [drift, coe_Phi_update, Function.update_self]
  refine hs1.congr_deriv ?_
  change (_ * √(a i (Phi a x i)) * √(a i (Phi a x i)) -
    b (Function.update (Phi a x) i (Phi a x i)) i *
    (_ * √(a i (Phi a x i)) / (2 * √(a i (Phi a x i))))) /
    √(a i (Phi a x i)) ^ 2 - (_ * √(a i (Phi a x i)) * (4 * √(a i (Phi a x i))) -
    deriv (a i) (Phi a x i) * (4 * (_ * √(a i (Phi a x i)) / (2 * √(a i (Phi a x i)))))) /
    (4 * √(a i (Phi a x i))) ^ 2 = _
  rw [Function.update_eq_self]
  set A := a i (Phi a x i)
  set r := √A
  rw [← hq]
  field_simp
  ring

/-- The zero order term in the original coordinates. -/
private theorem coe_Wth {a : Fin d → ℝ → ℝ} (h : DiffusionHypotheses d a) {b : E d → E d}
    (hb : DriftHypotheses d b) {V : E d → ℝ}
    (hV : ContDiffOn ℝ 2 V (closedOrthant d)) (θ : ℝ) {z : E d} (hz : z ∈ orthant d) :
    Wth (drift a b) (coe_Th a V θ) (Psi a z) = ∑ i, (pd i (fun y => b y i) z / 2 -
      deriv (a i) (z i) * b z i / a i (z i) / 2 - deriv (deriv (a i)) (z i) / 8 +
      3 / 32 * (deriv (a i) (z i) ^ 2 / a i (z i)) -
      θ ^ 2 / 2 * (a i (z i) * pd i V z ^ 2) - θ * (b z i * pd i V z)) := by
  obtain ⟨hx, hzz⟩ := (Psi_props h).1 z hz
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coe_pdTh h hV θ hx, coe_pddrift h hb hx, drift, hzz]
  have hA := (h i).2.2.2.1 _ (hz i)
  have hq := Real.sq_sqrt hA.le
  have hs := Real.sqrt_pos.2 hA
  set r := √(a i (z i))
  rw [← hq]
  field_simp
  ring

end

section

variable {d : ℕ}

private theorem coe_ev {s : Set (E d)} {p : E d → Prop} (h : ∀ᶠ z in spatialInfinity d s, p z) :
    ∃ R : ℝ, ∀ z ∈ s, R ≤ ‖z‖ → p z := by
  rw [spatialInfinity, eventually_inf_principal, eventually_comap, eventually_atTop] at h
  obtain ⟨R, hR⟩ := h
  exact ⟨R, fun z hz hz' => hR _ hz' z rfl hz⟩

private theorem coe_cube {R : ℝ} (hR : 0 < R) {z : E d} (hz : z ∈ orthant d) (h : R ≤ ‖z‖) :
    ¬ ∀ i, z i < R := fun h' => h.not_gt <| (pi_norm_lt_iff hR).2 fun i => by
  rw [Real.norm_of_nonneg (hz i).le]; exact h' i

/-- First order condition at a minimum with a Lipschitz penalty. -/
private theorem coe_fermat {g p : ℝ → ℝ} {D q κ t₀ : ℝ} (hg : HasDerivAt g D t₀)
    (hp : HasDerivAt p q t₀) (h : ∀ᶠ t in 𝓝 t₀, g t₀ - g t ≤ κ * |p t - p t₀|) :
    |D| ≤ κ * |q| := by
  have hg' := hasDerivAt_iff_tendsto_slope.1 hg
  have hp' := ((hasDerivAt_iff_tendsto_slope.1 hp).abs).const_mul κ
  rw [abs_le]
  constructor
  · have hle : 𝓝[>] t₀ ≤ 𝓝[≠] t₀ := nhdsWithin_mono _ fun t ht => ne_of_gt ht
    refine le_of_tendsto_of_tendsto (hp'.neg.mono_left hle) (hg'.mono_left hle) ?_
    filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with t ht h1
    have ht : 0 < t - t₀ := sub_pos.2 ht
    simp only [slope_def_field, abs_div, abs_of_pos ht]
    rw [← mul_div_assoc, ← neg_div]
    gcongr; linarith
  · have hle : 𝓝[<] t₀ ≤ 𝓝[≠] t₀ := nhdsWithin_mono _ fun t ht => ne_of_lt ht
    refine le_of_tendsto_of_tendsto (hg'.mono_left hle) (hp'.mono_left hle) ?_
    filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with t ht h1
    have ht : 0 < t₀ - t := sub_pos.2 ht
    simp only [slope_def_field, abs_div]
    rw [abs_sub_comm t t₀, abs_of_pos ht, ← mul_div_assoc, ← neg_sub t₀ t, div_neg, ← neg_div]
    gcongr; linarith

private theorem coe_up {z : E d} (hz : z ∈ closedOrthant d) (i : Fin d) :
    MapsTo (Function.update z i) (Ici 0) (closedOrthant d) := by
  intro t ht j
  rcases eq_or_ne j i with rfl | hj
  · simpa using ht
  · simpa [hj] using hz j

private theorem coe_lineW {f : E d → ℝ} (hf : DifferentiableOn ℝ f (closedOrthant d)) {z : E d}
    (hz : z ∈ closedOrthant d) (i : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (f ∘ Function.update z i) (coe_D f i (Function.update z i t)) (Ici 0) t :=
  (hf _ (coe_up hz i ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
    (hasDerivAt_update z i t).hasDerivWithinAt (coe_up hz i)

private theorem coe_bd {f : E d → ℝ} (hf : ContinuousOn f (closedOrthant d)) (R : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ z ∈ closedOrthant d, ‖z‖ ≤ R → |f z| ≤ B := by
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : E d) R).inter_left
    coe_closed).exists_bound_of_continuousOn (hf.mono inter_subset_left)
  exact ⟨|B|, abs_nonneg B, fun z hz hR => (hB z ⟨hz, by simpa using hR⟩).trans (le_abs_self B)⟩

/-- Linear growth from a lower gradient bound at infinity. -/
private theorem coe_growth {a : Fin d → ℝ → ℝ} (h : DiffusionHypotheses d a) {V : E d → ℝ}
    (hV : ContDiffOn ℝ 2 V (closedOrthant d)) (hpos : ∀ z ∈ closedOrthant d, 0 < V z)
    (hinf : Tendsto V (spatialInfinity d (closedOrthant d)) atTop) {m R : ℝ} (hm : 0 < m)
    (hgr : ∀ z ∈ orthant d, R ≤ ‖z‖ → m ≤ ∑ i, a i (z i) * coe_D V i z ^ 2) :
    ∃ κ C : ℝ, 0 < κ ∧ ∀ z ∈ orthant d, κ * ‖Psi a z‖ - C ≤ V z := by
  have hcl : ∀ z ∈ closedOrthant d, R ≤ ‖z‖ → m ≤ ∑ i, a i (z i) * coe_D V i z ^ 2 := by
    intro z hz hzR
    have hc : ContinuousOn (fun y : E d => ∑ i, a i (y i) * coe_D V i y ^ 2)
        (closedOrthant d) := continuousOn_finsetSum _ fun i _ =>
      ((h i).1.continuousOn.comp (continuous_apply i).continuousOn
        fun y (hy : y ∈ closedOrthant d) => hy i).mul
        ((coe_Dcont (by norm_num) hV i).pow 2)
    have h1 : Tendsto (fun ε : ℝ => fun i => z i + ε) (𝓝[>] 0) (𝓝[closedOrthant d] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
        have : Continuous fun ε : ℝ => fun i => z i + ε := by fun_prop
        simpa using this.tendsto 0
      · filter_upwards [self_mem_nhdsWithin] with ε hε i
        exact add_nonneg (hz i) (le_of_lt hε)
    refine ge_of_tendsto ((hc z hz).tendsto.comp h1) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    refine hgr _ (fun i => add_pos_of_nonneg_of_pos (hz i) hε) (hzR.trans ?_)
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => le_trans ?_ (norm_le_pi_norm _ i)
    rw [Real.norm_of_nonneg (hz i), Real.norm_of_nonneg (add_nonneg (hz i) hε.le)]
    linarith
  have hpc : ∀ i, ContinuousOn (fun z : E d => psi (a i) (z i)) (closedOrthant d) := fun i =>
    (psi_props h i).2.1.comp (continuous_apply i).continuousOn fun y hy => hy i
  choose B hB0 hB using fun i => coe_bd (hpc i) R
  set κ := √(m / (d + 1))
  have hκ : 0 < κ := Real.sqrt_pos.2 (by positivity)
  have hκ2 : κ ^ 2 = m / (d + 1) := Real.sq_sqrt (by positivity)
  refine ⟨κ, κ * ∑ i, B i, hκ, fun z₀ hz₀ => ?_⟩
  obtain ⟨z, hz, hmin⟩ := ContinuousOn.exists_isMinOn'
    (f := fun z => V z + κ * ∑ i, |psi (a i) (z i) - psi (a i) (z₀ i)|)
    (hV.continuousOn.add (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      ((hpc i).sub continuousOn_const).abs))) coe_closed (coe_subO hz₀) (by
        rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
        filter_upwards [hinf.eventually_ge_atTop (V z₀)] with y hy
        simpa using hy.trans (le_add_of_nonneg_right (by positivity)))
  have hmin' : ∀ y ∈ closedOrthant d, V z + κ * ∑ i, |psi (a i) (z i) - psi (a i) (z₀ i)| ≤
    V y + κ * ∑ i, |psi (a i) (y i) - psi (a i) (z₀ i)| := fun y hy => hmin hy
  have hzR : ‖z‖ < R := by
    by_contra! hc
    refine (hcl z hz hc).not_gt ?_
    have key : ∀ i ∈ Finset.univ, a i (z i) * coe_D V i z ^ 2 ≤ κ ^ 2 := by
      intro i _
      rcases (hz i).eq_or_lt with h0 | h0
      · rw [← h0, (h i).2.1, zero_mul]; positivity
      have hA := (h i).2.2.2.1 _ h0
      have hd : HasDerivAt (V ∘ Function.update z i) (coe_D V i z) (z i) := by
        have h1 := coe_lineW (hV.differentiableOn (by norm_num)) hz i h0.le
        rw [Function.update_eq_self] at h1
        exact h1.hasDerivAt (Ici_mem_nhds h0)
      have h2 := coe_fermat (κ := κ) hd ((psi_props h i).1 _ h0) (by
        filter_upwards [Ici_mem_nhds h0] with t ht
        have h3 := hmin' _ (coe_up hz i ht)
        have h4 : ∑ j, |psi (a j) (Function.update z i t j) - psi (a j) (z₀ j)| ≤
            ∑ j, |psi (a j) (z j) - psi (a j) (z₀ j)| + |psi (a i) t - psi (a i) (z i)| := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ (fun j => |psi (a j) (z j) - _|) (Finset.mem_univ i)]
          have h5 : ∀ j ∈ Finset.univ.erase i,
              |psi (a j) (Function.update z i t j) - psi (a j) (z₀ j)| =
              |psi (a j) (z j) - psi (a j) (z₀ j)| := fun j hj => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [Finset.sum_congr rfl h5, Function.update_self]
          linarith [abs_sub_le (psi (a i) t) (psi (a i) (z i)) (psi (a i) (z₀ i))]
        have h6 := mul_le_mul_of_nonneg_left h4 hκ.le
        simp only [Function.comp_apply, Function.update_eq_self]
        linarith)
      have hs := Real.sqrt_pos.2 hA
      rw [abs_of_pos (inv_pos.2 hs), ← div_eq_mul_inv, le_div_iff₀ hs] at h2
      calc a i (z i) * coe_D V i z ^ 2 = (|coe_D V i z| * √(a i (z i))) ^ 2 := by
            rw [mul_pow, sq_abs, Real.sq_sqrt hA.le, mul_comm]
        _ ≤ κ ^ 2 := by gcongr
    refine (Finset.sum_le_sum key).trans_lt ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hκ2, ← mul_div_assoc,
      div_lt_iff₀ (by positivity)]
    linarith
  have h1 := hmin' z₀ (coe_subO hz₀)
  simp only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero, add_zero] at h1
  have h2 : ‖Psi a z₀‖ ≤ ∑ i, |psi (a i) (z i) - psi (a i) (z₀ i)| + ∑ i, B i := by
    calc ‖Psi a z₀‖ ≤ ∑ i, |psi (a i) (z₀ i)| := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
          exact Finset.single_le_sum (f := fun i => |psi (a i) (z₀ i)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      _ ≤ ∑ i, (|psi (a i) (z i) - psi (a i) (z₀ i)| + B i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h3 := hB i z hz hzR.le
          have h4 := abs_sub_abs_le_abs_sub (psi (a i) (z₀ i)) (psi (a i) (z i))
          rw [abs_sub_comm] at h4
          linarith
      _ = _ := Finset.sum_add_distrib
  have h3 := mul_le_mul_of_nonneg_left h2 hκ.le
  linarith [hpos z hz]

end

section

variable {d : ℕ}

/-- A diffusion coefficient is at least linear on bounded intervals. -/
private theorem coe_low {A : ℝ → ℝ} (hA : ContDiffOn ℝ 2 A (Ici 0)) (h0 : A 0 = 0)
    (h1 : 0 < derivWithin A (Ici 0) 0) (hp : ∀ s, 0 < s → 0 < A s) (R : ℝ) :
    ∃ κ, 0 < κ ∧ ∀ s, 0 < s → s ≤ R → κ * s ≤ A s := by
  have hd := ((hA.differentiableOn (by norm_num)) 0 self_mem_Ici).hasDerivWithinAt.Ioi_of_Ici
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at hd
  obtain ⟨δ, hδ, hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hd.eventually_const_lt (half_lt_self h1))
  have hδ : 0 < δ := hδ
  rcases lt_or_ge R δ with hR | hR
  · refine ⟨_, half_pos h1, fun s hs hsR => ?_⟩
    have := hδ' ⟨hs, hsR.trans_lt hR⟩
    simp only [mem_ofPred_eq, slope_def_field, h0, sub_zero] at this
    exact ((lt_div_iff₀ hs).1 this).le
  · obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hR)
      (hA.continuousOn.mono fun s hs => hδ.le.trans hs.1)
    have hAt := hp t (hδ.trans_le ht.1)
    have hR0 := hδ.trans_le hR
    refine ⟨min (derivWithin A (Ici 0) 0 / 2) (A t / R), by positivity, fun s hs hsR => ?_⟩
    rcases lt_or_ge s δ with h | h
    · have := hδ' ⟨hs, h⟩
      simp only [mem_ofPred_eq, slope_def_field, h0, sub_zero] at this
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le).trans ((lt_div_iff₀ hs).1 this).le
    · refine (mul_le_mul (min_le_right _ _) hsR hs.le (by positivity)).trans ?_
      rw [div_mul_cancel₀ _ hR0.ne']
      exact hmin ⟨h, hsR⟩

private theorem coe_dd {A : ℝ → ℝ} (hA : ContDiffOn ℝ 2 A (Ici 0)) (hp : ∀ s, 0 < s → 0 < A s)
    (h : ∃ M : ℝ, ∀ᶠ s in atTop, |derivWithin A (Ici 0) s| ^ 2 / A s +
      derivWithin (derivWithin A (Ici 0)) (Ici 0) s ≤ M) :
    ∃ M, 0 ≤ M ∧ ∀ s, 0 < s → deriv (deriv A) s ≤ M := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨S, hS⟩ := eventually_atTop.1 hM
  have hc : ContinuousOn (derivWithin (derivWithin A (Ici 0)) (Ici 0)) (Ici 0) :=
    (hA.derivWithin (m := 1) (uniqueDiffOn_Ici 0) (by norm_num)).continuousOn_derivWithin
      (uniqueDiffOn_Ici 0) le_rfl
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.mono (fun s (hs : s ∈ Icc 0 S) => hs.1))
  refine ⟨|M| + |B|, by positivity, fun s hs => ?_⟩
  rw [← (coe_a hA hs).2.2.2]
  rcases le_total s S with h | h
  · linarith [le_abs_self B, abs_nonneg M, (le_abs_self _).trans (hB s ⟨hs.le, h⟩)]
  · have : 0 ≤ |derivWithin A (Ici 0) s| ^ 2 / A s := div_nonneg (sq_nonneg _) (hp s hs).le
    linarith [le_abs_self M, abs_nonneg B, hS s h]

/-- The summand of the zero order term. -/
private def coe_T (a : Fin d → ℝ → ℝ) (b : E d → E d) (V : E d → ℝ) (θ : ℝ) (i : Fin d) (z : E d) :
    ℝ :=
  pd i (fun y => b y i) z / 2 - deriv (a i) (z i) * b z i / a i (z i) / 2 -
    deriv (deriv (a i)) (z i) / 8 + 3 / 32 * (deriv (a i) (z i) ^ 2 / a i (z i)) -
    θ ^ 2 / 2 * (a i (z i) * pd i V z ^ 2) - θ * (b z i * pd i V z)

/-- Lower bound on bounded regions, up to the faces. -/
private theorem coe_region {a : Fin d → ℝ → ℝ} (h : DiffusionHypotheses d a) {b : E d → E d}
    (hb : DriftHypotheses d b) {V : E d → ℝ} (hV : ContDiffOn ℝ 2 V (closedOrthant d))
    {θ : ℝ} (hθ : 0 < θ) (R : ℝ) (i : Fin d) :
    ∃ K, ∀ z ∈ orthant d, ‖z‖ ≤ R → -K ≤ coe_T a b V θ i z := by
  obtain ⟨hA, h0, h1, hp, h2, -⟩ := h i
  obtain ⟨κ, hκ, hκ'⟩ := coe_low hA h0 h1 hp R
  obtain ⟨M, hM0, hM⟩ := coe_dd hA hp h2
  have hco : ∀ {g : ℝ → ℝ}, ContinuousOn g (Ici 0) →
      ContinuousOn (fun z : E d => g (z i)) (closedOrthant d) := fun hg =>
    hg.comp (continuous_apply i).continuousOn fun y (hy : y ∈ closedOrthant d) => hy i
  have hDV := coe_Dcont (by norm_num) hV i
  obtain ⟨K1, hK1, h1'⟩ := coe_bd (coe_Dcont le_rfl (hb.1 i) i) R
  obtain ⟨K2, hK2, h2'⟩ := coe_bd
    (hco (hA.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num))) R
  obtain ⟨K3, hK3, h3'⟩ := coe_bd ((hco hA.continuousOn).mul (hDV.pow 2)) R
  obtain ⟨K4, hK4, h4'⟩ := coe_bd ((hb.1 i).continuousOn.mul hDV) R
  refine ⟨K1 + K2 * K1 / κ + M + θ ^ 2 / 2 * K3 + θ * K4, fun z hz hR => ?_⟩
  have hzc := coe_subO hz
  have hzi := hz i
  have hAz := hp _ hzi
  have hbz : |b z i| ≤ K1 * z i := by
    have := (convex_Icc 0 (z i)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t (ht : t ∈ Icc 0 (z i)) => (coe_lineW ((hb.1 i).differentiableOn one_ne_zero)
        hzc i ht.1).mono Icc_subset_Ici_self)
      (fun t ht => h1' _ (coe_up hzc i ht.1) (le_trans ?_ hR))
      (left_mem_Icc.2 hzi.le) (right_mem_Icc.2 hzi.le)
    · simpa [hb.2 _ (coe_up hzc i self_mem_Ici) i, abs_of_pos hzi] using this
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
      refine le_trans ?_ (norm_le_pi_norm z j)
      rcases eq_or_ne j i with rfl | hj
      · simpa [abs_of_nonneg ht.1, abs_of_pos hzi] using ht.2
      · simp [hj]
  replace h1' := h1' z hzc hR
  replace h2' := h2' z hzc hR
  replace h3' := h3' z hzc hR
  replace h4' := h4' z hzc hR
  simp only [Pi.mul_apply, Pi.pow_apply] at h3' h4'
  rw [(coe_cd hz (coe_diff le_rfl (hb.1 i) hz) i).2] at h1'
  rw [(coe_cd hz (coe_diff (by norm_num) hV hz) i).2] at h3' h4'
  rw [(coe_a hA hzi).2.2.1] at h2'
  have h5 : |deriv (a i) (z i) * b z i / a i (z i)| ≤ K2 * K1 / κ := by
    rw [abs_div, abs_mul, abs_of_pos hAz, div_le_div_iff₀ hAz hκ]
    calc |deriv (a i) (z i)| * |b z i| * κ ≤ K2 * (K1 * z i) * κ := by gcongr
      _ = K2 * K1 * (κ * z i) := by ring
      _ ≤ _ := by gcongr; exact hκ' _ hzi ((Real.le_norm_self _).trans
        ((norm_le_pi_norm z i).trans hR))
  have h6 : 0 ≤ deriv (a i) (z i) ^ 2 / a i (z i) := div_nonneg (sq_nonneg _) hAz.le
  have h7 := mul_le_mul_of_nonneg_left (abs_le.1 h3').2 (by positivity : 0 ≤ θ ^ 2 / 2)
  have h8 := mul_le_mul_of_nonneg_left (abs_le.1 h4').2 hθ.le
  have h9 := hM _ hzi
  rw [coe_T]
  linarith [(abs_le.1 h1').1, (abs_le.1 h5).2, (abs_nonneg _).trans h5]

/-- The summand of the numerator of the third clause of H3. -/
private def coe_s3 (a : Fin d → ℝ → ℝ) (b : E d → E d) (V : E d → ℝ) (i : Fin d) (z : E d) : ℝ :=
  |coordinateDerivative d (fun y => b y i) i z| +
    |derivWithin (a i) (Ici 0) (z i) * b z i| / a i (z i) +
    |derivWithin (a i) (Ici 0) (z i) * coordinateDerivative d V i z| +
    |a i (z i) * coordinateDerivative d (coordinateDerivative d V i) i z|

/-- The summand in the fourth clause of H3. -/
private def coe_s4 (a : Fin d → ℝ → ℝ) (b : E d → E d) (V : E d → ℝ) (i : Fin d) (z : E d) : ℝ :=
  a i (z i) * |coordinateDerivative d V i z| ^ 2 + b z i ^ 2 / a i (z i)

/-- The estimates at infinity. -/
private theorem coe_infty {a : Fin d → ℝ → ℝ} {b : E d → E d} {V : E d → ℝ}
    (hH3 : LyapunovHypotheses d a b V) (hH4 : ComingDownFromInfinityHypotheses d a b V)
    {ε : ℝ} (hε : 0 < ε) : ∃ C C' R : ℝ, 0 < C ∧ 0 < C' ∧ ∀ z ∈ orthant d, R ≤ ‖z‖ →
      1 ≤ -driftDerivative d b V z ∧
      ∑ i, coe_s3 a b V i z ≤ ε * -driftDerivative d b V z ∧
      ∑ i, coe_s4 a b V i z ≤ C * -driftDerivative d b V z ∧
      (∑ i, a i (z i) * coordinateDerivative d (coordinateDerivative d V i) i z) / 2 +
        driftDerivative d b V z ≤ -C' * (V z - 1) := by
  obtain ⟨-, hpos, -, hdr, -, hra, C, R1, hC, hR1, hCR⟩ := hH3
  obtain ⟨C', γ, R4, hC', hγ, hR4, -, hgen⟩ := hH4
  have hle : spatialInfinity d (orthant d) ≤ spatialInfinity d (closedOrthant d) :=
    inf_le_inf_left _ (principal_mono.2 fun _ => coe_subO)
  obtain ⟨R, hR⟩ := coe_ev (((hdr.mono_left hle).eventually_le_atBot (-1)).and
    (hra.eventually (Metric.ball_mem_nhds 0 hε)))
  refine ⟨C, C', max R (max R1 R4), hC, hC', fun z hz hzR => ?_⟩
  obtain ⟨hR', hR1', hR4'⟩ := by simpa only [max_le_iff] using hzR
  obtain ⟨h1, h2⟩ := hR z hz hR'
  have hG : 0 < -driftDerivative d b V z := by linarith
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · rw [dist_zero_right, norm_div, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_neg (a := driftDerivative d b V z) (by linarith), div_lt_iff₀ hG] at h2
    exact (le_abs_self _).trans h2.le
  · have : ∑ i, coe_s4 a b V i z ≤ _ := hCR z hz (coe_cube hR1 hz hR1')
    linarith
  · refine (hgen z hz fun h => coe_cube hR4 hz hR4' fun i => (h i).2).trans ?_
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    gcongr
    have hV := hpos z (coe_subO hz)
    rcases le_total 1 (V z) with h | h
    · have := Real.rpow_le_rpow_of_exponent_le h (by linarith : 1 ≤ γ + 1)
      rw [Real.rpow_one] at this
      linarith
    · linarith [Real.rpow_nonneg hV.le (γ + 1)]

private theorem coer_of_H {a : Fin d → ℝ → ℝ} {b : E d → E d} {V : E d → ℝ}
    (hH1 : DiffusionHypotheses d a) (hH2 : DriftHypotheses d b)
    (hH3 : LyapunovHypotheses d a b V) (hH4 : ComingDownFromInfinityHypotheses d a b V) :
    ∃ (Θ : E d → ℝ) (c0 C0 : ℝ), Coer (drift a b) Θ c0 C0 := by
  have hV := hH3.1
  obtain ⟨C₁, _, R₁, hC₁, -, hinf₁⟩ := coe_infty hH3 hH4 one_pos
  have hcV : ∀ {z}, z ∈ orthant d → ∀ i, coordinateDerivative d V i z = pd i V z ∧
    coe_D V i z = pd i V z := fun hz i => coe_cd hz (coe_diff (by norm_num) hV hz) i
  obtain ⟨κ, C2, hκ, hgrow⟩ := coe_growth hH1 hV hH3.2.1 hH3.2.2.1 (R := R₁)
    (inv_pos.2 hC₁) (by
      intro z hz hR
      obtain ⟨h1, -, h2, -⟩ := hinf₁ z hz hR
      have hp : ∀ i, 0 < a i (z i) := fun i => (hH1 i).2.2.2.1 _ (hz i)
      have h3 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (r := fun i => b z i * coordinateDerivative d V i z) (f := fun i => b z i ^ 2 / a i (z i))
        (g := fun i => a i (z i) * coe_D V i z ^ 2)
        (fun i _ => div_nonneg (sq_nonneg _) (hp i).le)
        (fun i _ => mul_nonneg (hp i).le (sq_nonneg _)) fun i _ => by
          have := (hp i).ne'
          rw [(hcV hz i).1, (hcV hz i).2]; apply le_of_eq; field_simp
      have h4 : 0 ≤ ∑ i, a i (z i) * coe_D V i z ^ 2 :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (sq_nonneg _)
      have h5 : ∑ i, a i (z i) * |coordinateDerivative d V i z| ^ 2 =
          ∑ i, a i (z i) * coe_D V i z ^ 2 := by
        simp only [sq_abs, (hcV hz _).1, (hcV hz _).2]
      simp only [coe_s4] at h2
      rw [Finset.sum_add_distrib, h5] at h2
      change driftDerivative d b V z ^ 2 ≤ _ at h3
      set G := driftDerivative d b V z
      set T := ∑ i, a i (z i) * coe_D V i z ^ 2
      have h6 := h3.trans (mul_le_mul_of_nonneg_right (by linarith : _ ≤ C₁ * -G) h4)
      have h7 : -G ≤ C₁ * T := le_of_mul_le_mul_left (by linarith) (by linarith : 0 < -G)
      rw [inv_le_iff_one_le_mul₀' hC₁]
      linarith)
  set θ := C₁⁻¹
  have hθ : 0 < θ := inv_pos.2 hC₁
  obtain ⟨_, C', R₂, -, hC', hinf₂⟩ := coe_infty hH3 hH4 (ε := min (θ / 2) 1) (by positivity)
  choose M hM0 hM using fun i => coe_dd (hH1 i).1 (hH1 i).2.2.2.1 (hH1 i).2.2.2.2.1
  choose K hK using coe_region hH1 hH2 hV hθ (max R₁ R₂)
  obtain ⟨B, hB0, hB⟩ := coe_bd hV.continuousOn (max R₁ R₂)
  refine ⟨coe_Th a V θ, θ * C' / 8 * κ, max (θ * C' / 8 * (C2 + 1) + (∑ i, M i) / 8)
    (∑ i, K i + θ * C' / 8 * (B + C2)), coe_Th_smooth hH1 hV θ, by positivity, fun x hx => ?_⟩
  obtain ⟨hz, hzx⟩ := (Psi_props hH1).2.1 x hx
  rw [← hzx, coe_Wth hH1 hH2 hV θ hz]
  change _ ≤ ∑ i, coe_T a b V θ i (Phi a x)
  set z := Phi a x
  have hg := mul_le_mul_of_nonneg_left (hgrow z hz) (by positivity : 0 ≤ θ * C' / 8)
  rcases le_total (max R₁ R₂) ‖z‖ with hR | hR
  · obtain ⟨hR1, hR2⟩ := max_le_iff.1 hR
    obtain ⟨-, -, h4, -⟩ := hinf₁ z hz hR1
    obtain ⟨h1, h3, -, h5⟩ := hinf₂ z hz hR2
    have hT : ∀ i ∈ Finset.univ, -(coe_s3 a b V i z / 2) - M i / 8 - θ ^ 2 / 2 * coe_s4 a b V i z -
        θ * (b z i * coordinateDerivative d V i z) ≤ coe_T a b V θ i z := by
      intro i _
      have hA := (hH1 i).2.2.2.1 _ (hz i)
      have hbi := (coe_cd hz (coe_diff le_rfl (hH2.1 i) hz) i).1
      have h6 : 0 ≤ deriv (a i) (z i) ^ 2 / a i (z i) := div_nonneg (sq_nonneg _) hA.le
      have h7 : 0 ≤ θ ^ 2 / 2 * (b z i ^ 2 / a i (z i)) :=
        mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) hA.le)
      have h8 : deriv (a i) (z i) * b z i / a i (z i) ≤
          |deriv (a i) (z i) * b z i| / a i (z i) := by gcongr; exact le_abs_self _
      rw [coe_s3, coe_s4, coe_T, hbi, (coe_a (hH1 i).1 (hz i)).2.2.1, (hcV hz i).1, sq_abs]
      linarith [hM i _ (hz i), neg_abs_le (pd i (fun y => b y i) z),
        abs_nonneg (deriv (a i) (z i) * pd i V z),
        abs_nonneg (a i (z i) * coordinateDerivative d (coordinateDerivative d V i) i z)]
    have hS := Finset.sum_le_sum hT
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      Finset.sum_neg_distrib] at hS
    change _ - θ * driftDerivative d b V z ≤ _ at hS
    have h9 : -∑ i, coe_s3 a b V i z ≤
        ∑ i, a i (z i) * coordinateDerivative d (coordinateDerivative d V i) i z := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hA := (hH1 i).2.2.2.1 _ (hz i)
      rw [coe_s3]
      have : 0 ≤ |derivWithin (a i) (Ici 0) (z i) * b z i| / a i (z i) := by positivity
      linarith [neg_abs_le (a i (z i) * coordinateDerivative d (coordinateDerivative d V i) i z),
        abs_nonneg (coordinateDerivative d (fun y => b y i) i z),
        abs_nonneg (derivWithin (a i) (Ici 0) (z i) * coordinateDerivative d V i z)]
    set G := driftDerivative d b V z
    have hG : 0 ≤ -G := by linarith
    have h10 := h3.trans (mul_le_mul_of_nonneg_right (min_le_left (θ / 2) 1) hG)
    have h11 := h3.trans (mul_le_mul_of_nonneg_right (min_le_right (θ / 2) 1) hG)
    have h12 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ θ ^ 2 / 2)
    have h13 : θ ^ 2 / 2 * (C₁ * -G) = θ / 2 * -G := by
      have : θ * C₁ = 1 := inv_mul_cancel₀ hC₁.ne'
      linear_combination θ / 2 * -G * this
    have h14 := mul_le_mul_of_nonneg_left (by linarith : C' * (V z - 1) ≤ 2 * -G)
      (by positivity : 0 ≤ θ / 8)
    linarith [le_max_left (θ * C' / 8 * (C2 + 1) + (∑ i, M i) / 8)
      (∑ i, K i + θ * C' / 8 * (B + C2))]
  · have hS := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hK i z hz hR
    rw [Finset.sum_neg_distrib] at hS
    have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB z (coe_subO hz) hR))
      (by positivity : 0 ≤ θ * C' / 8)
    linarith [le_max_right (θ * C' / 8 * (C2 + 1) + (∑ i, M i) / 8)
      (∑ i, K i + θ * C' / 8 * (B + C2))]

end

section

variable {d : ℕ}

/-- The change of variable as a homeomorphism of the orthant. -/
private def psiHomeo {a : Fin d → ℝ → ℝ} (h : DiffusionHypotheses d a) : orthant d ≃ₜ orthant d
    where
  toFun z := ⟨Psi a z.1, ((Psi_props h).1 z.1 z.2).1⟩
  invFun x := ⟨Phi a x.1, ((Psi_props h).2.1 x.1 x.2).1⟩
  left_inv z := Subtype.ext ((Psi_props h).1 z.1 z.2).2
  right_inv x := Subtype.ext ((Psi_props h).2.1 x.1 x.2).2
  continuous_toFun := Continuous.subtype_mk
    (continuousOn_iff_continuous_domRestrict.1 (Psi_props h).2.2.1.continuousOn) _
  continuous_invFun := Continuous.subtype_mk
    (continuousOn_iff_continuous_domRestrict.1 (Psi_props h).2.2.2.continuousOn) _

private theorem isOpen_orthant (d : ℕ) : IsOpen (orthant d) := by
  have : orthant d = ⋂ i, {z : Fin d → ℝ | 0 < z i} := by ext; simp [orthant]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

section transport

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

private theorem int_map (e : S ≃ₜ S) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : Measure S) (f : S → F) : ∫ y, f y ∂m.map e.symm = ∫ y, f (e.symm y) ∂m :=
  e.symm.measurableEmbedding.integral_map f

/-- Transport of a semigroup along a homeomorphism. -/
private theorem SG.transport {P : ℝ → S → Measure S} (h : SG P) (e : S ≃ₜ S) :
    SG fun t z => (P t (e z)).map e.symm where
  meas := (Measure.measurable_map _ e.symm.continuous.measurable).comp
    (h.meas.comp (measurable_fst.prodMk (e.continuous.measurable.comp measurable_snd)))
  mass t x := by
    rw [Measure.map_apply e.symm.continuous.measurable MeasurableSet.univ]; exact h.mass _ _
  zero x := by
    rw [h.zero, Measure.map_dirac' e.symm.continuous.measurable, e.symm_apply_apply]
  semi s t hs ht x A hA := by
    rw [Measure.map_apply e.symm.continuous.measurable hA,
      h.semi s t hs ht _ _ (e.symm.continuous.measurable hA),
      e.symm.measurableEmbedding.lintegral_map]
    refine lintegral_congr fun y => ?_
    rw [Measure.map_apply e.symm.continuous.measurable hA, e.apply_symm_apply]
  equi T hT x₀ ε hε := by
    filter_upwards [e.continuous.continuousAt.eventually (h.equi T hT (e x₀) ε hε)] with
      x hx t ht g hg hb
    rw [int_map, int_map]
    exact hx t ht _ (hg.comp e.symm.continuous.measurable) fun y => hb _
  time x t ht ε hε := by
    filter_upwards [h.time (e x) t ht ε hε] with t' h' g hg hb
    rw [int_map, int_map]
    exact h' _ (hg.comp e.symm.continuous.measurable) fun y => hb _
  irred t ht x U hU hne := by
    rw [Measure.map_apply e.symm.continuous.measurable hU.measurableSet]
    exact h.irred t ht _ _ (hU.preimage e.symm.continuous)
      (hne.preimage e.symm.surjective)
  tight t ht ε hε := by
    obtain ⟨K, hK, h'⟩ := h.tight t ht ε hε
    refine ⟨e.symm '' K, hK.image e.symm.continuous, fun x => ?_⟩
    rw [e.symm.measurableEmbedding.map_apply]
    refine le_trans (measure_mono ?_) (h' (e x))
    intro y hy hyK
    exact hy ⟨y, hyK, rfl⟩

private theorem Perron.transport {P : ℝ → S → Measure S} {r : ℝ} {φ : S →ᵇ ℝ} {μ : Measure S}
    (h : Perron P r φ μ) (e : S ≃ₜ S) :
    Perron (fun t z => (P t (e z)).map e.symm) r (φ.compContinuous ⟨e, e.continuous⟩)
      (μ.map e.symm) where
  r_pos := h.r_pos
  φ_pos x := h.φ_pos _
  prob := by
    have := h.prob
    exact ⟨by rw [Measure.map_apply e.symm.continuous.measurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  right t ht x := by
    rw [int_map]; simpa using h.right t ht (e x)
  left t ht A hA := by
    rw [e.symm.measurableEmbedding.lintegral_map,
      Measure.map_apply e.symm.continuous.measurable hA,
      ← h.left t ht _ (e.symm.continuous.measurable hA)]
    refine lintegral_congr fun y => ?_
    rw [Measure.map_apply e.symm.continuous.measurable hA, e.apply_symm_apply]

private theorem Second.transport {P : ℝ → S → Measure S} {μ : Measure S} {ρ w : ℝ} {g : S →ᵇ ℂ}
    (h : Second P μ ρ w g) (e : S ≃ₜ S) :
    Second (fun t z => (P t (e z)).map e.symm) (μ.map e.symm) ρ w
      (g.compContinuous ⟨e, e.continuous⟩) := by
  refine ⟨fun h0 => h.1 ?_, ?_, fun t ht x => ?_⟩
  · ext y
    simpa using DFunLike.congr_fun h0 (e.symm y)
  · rw [int_map]; simpa using h.2.1
  · rw [int_map]; simpa using h.2.2 t ht (e x)

private theorem Gap.transport {P : ℝ → S → Measure S} {r : ℝ} {φ : S →ᵇ ℝ} {μ : Measure S} {ρ : ℝ}
    (h : Gap P r φ μ ρ) (e : S ≃ₜ S) :
    Gap (fun t z => (P t (e z)).map e.symm) r (φ.compContinuous ⟨e, e.continuous⟩)
      (μ.map e.symm) ρ := by
  refine ⟨h.1, h.2.1, fun ρ' hρ' => ?_⟩
  obtain ⟨C, hC⟩ := h.2.2 ρ' hρ'
  refine ⟨|C|, fun t ht f x => ?_⟩
  have h1 := hC t ht (f.compContinuous ⟨e.symm, e.symm.continuous⟩) (e x)
  rw [int_map, int_map, int_map]
  simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
    e.apply_symm_apply] at h1 ⊢
  refine h1.trans ?_
  have h2 : ‖f.compContinuous ⟨e.symm, e.symm.continuous⟩‖ ≤ ‖f‖ :=
    BoundedContinuousFunction.norm_compContinuous_le _ _
  have h3 : 0 ≤ ρ' ^ t := Real.rpow_nonneg (h.1.trans hρ'.le) _
  gcongr
  exact le_abs_self C

end transport

/-- A nonzero second eigenfunction vanishes on a null set only. -/
private theorem ae_ne (hd : 0 < d) {c : E d → E d} {p : ℝ → E d → Measure (E d)}
    {q : E d → E d → ℝ → E d → Measure (E d)} (K : KD d c p q) {μ : Measure (orthant d)}
    {ρ w : ℝ} (hρ : 0 < ρ) {g : orthant d →ᵇ ℂ} (h : Second (pX p) μ ρ w g) :
    volume {x | x ∈ orthant d ∧ ext g x = 0} = 0 := by
  by_contra hne
  have hg : ContinuousOn (ext g) (orthant d) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine g.continuous.congr fun x => ?_
    simp [ext, x.2]
  have hA : Appr c (Real.log ρ + w * Complex.I) (ext g) := by
    refine moll K.c_smooth hg fun ζ h1 h2 h3 => weak_eq K (fun t ht x => ?_) h1 h2 h3
    rw [h.2.2 t ht x]
    congr 1
    rw [Real.rpow_def_of_pos hρ, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  refine h.1 ?_
  ext x
  have := ucp hd K.c_smooth hg hA (pos_iff_ne_zero.2 hne) x.1 x.2
  simpa [ext, x.2] using this

private theorem ae_transport {a : Fin d → ℝ → ℝ} (h : DiffusionHypotheses d a) {g : orthant d → ℂ}
    (h0 : volume {x | x ∈ orthant d ∧ ext g x = 0} = 0) :
    ∀ᵐ z ∂orthantVolume d, g (psiHomeo h z) ≠ 0 := by
  have h1 : volume (Phi a '' {x | x ∈ orthant d ∧ ext g x = 0}) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (((Psi_props h).2.2.2.differentiableOn (by norm_num)).mono fun x hx => hx.1) h0
  rw [ae_iff, orthantVolume,
    (MeasurableEmbedding.subtype_coe (isOpen_orthant d).measurableSet).comap_apply]
  refine measure_mono_null ?_ h1
  rintro _ ⟨z, hz, rfl⟩
  have h2 := (Psi_props h).1 z.1 z.2
  refine ⟨Psi a z.1, ⟨h2.1, ?_⟩, h2.2⟩
  have hz' : g ⟨Psi a z.1, h2.1⟩ = 0 := not_not.1 hz
  simpa [ext, h2.1] using hz'

private theorem main_thm
    (d : ℕ) (hd : 0 < d) (a : Fin d → ℝ → ℝ)
    (b : (Fin d → ℝ) → Fin d → ℝ) (V : (Fin d → ℝ) → ℝ)
    (hH1 : DiffusionHypotheses d a) (hH2 : DriftHypotheses d b)
    (hH3 : LyapunovHypotheses d a b V)
    (hH4 : ComingDownFromInfinityHypotheses d a b V)
    (P : orthant d → Measure (Path d)) (hPmeas : Measurable P)
    (hmodel : ∀ x, IsAbsorbedDiffusionLaw d a b x (P x)) :
    (∀ lambda : ℝ, 0 < lambda → ∃ (R : ℝ) (M : ℝ≥0∞), 0 < R ∧ M < ⊤ ∧
      ∀ x : orthant d, x.val ∉ positiveBox d R →
        exponentialExitMoment d P lambda R x ≤ M) ∧
    ∃ (μ₁ : Measure (orthant d)) (r₁ ε₀ : ℝ),
      IsQSD d P μ₁ ∧ (∀ ν : Measure (orthant d), IsQSD d P ν → ν = μ₁) ∧
      0 < r₁ ∧ 0 < ε₀ ∧ ε₀ ≤ r₁ ∧
      (∀ μ : Measure (orthant d), IsProbabilityMeasure μ →
        (∀ t : ℝ≥0, 0 < killedLaw d P μ t univ) ∧
        ∀ f : orthant d →ᵇ ℝ, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          Tendsto (fun t : ℝ≥0 => Real.exp ((r₁ - ε) * t) *
            |survivalExpectation d P μ f t - ∫ y, f y ∂μ₁|) atTop (𝓝 0)) ∧
      (∃ f : orthant d →ᵇ ℝ, ∀ᵐ x ∂orthantVolume d,
        ∃ K : ℝ → Set ℝ,
          (∀ ε : ℝ, 0 < ε → ε < ε₀ → MeasurableSet (K ε) ∧ K ε ⊆ Ioi 0) ∧
          (∀ ε₁ ε₂ : ℝ, 0 < ε₁ → ε₁ < ε₂ → ε₂ < ε₀ → K ε₂ ⊆ K ε₁) ∧
          Tendsto (fun ε : ℝ => unitIntervalDensity (K ε)) (𝓝[>] 0) (𝓝 1) ∧
          (∀ ε : ℝ, 0 < ε → ε < ε₀ →
            (∀ T : ℝ, ∃ t ∈ K ε, T < t) ∧
            Tendsto (fun t : ℝ => Real.exp ((r₁ + ε) * t) *
              |survivalExpectation d P (Measure.dirac x) f t.toNNReal -
                ∫ y, f y ∂μ₁|) (atTop ⊓ Filter.principal (K ε)) atTop)) := by
  refine ⟨fun l hl => exit_moment hH1 hH2 hH3 hH4 hmodel l hl, ?_⟩
  have K := KD_of_model hH1 hH2 hPmeas hmodel
  have hS := SG_of_KD K (tight_of_H hH1 hH2 hH3 hH4 K)
  obtain ⟨Θ, c0, C0, hW⟩ := coer_of_H hH1 hH2 hH3 hH4
  have : Nonempty (orthant d) := ⟨⟨fun _ => 1, fun _ => zero_lt_one⟩⟩
  have : LocallyCompactSpace (orthant d) := (isOpen_orthant d).locallyCompactSpace
  have : IsLocallyFiniteMeasure (orthantVolume d) :=
    have : IsFiniteMeasureOnCompacts (orthantVolume d) := .comap' _ continuous_subtype_val
      (MeasurableEmbedding.subtype_coe (isOpen_orthant d).measurableSet)
    inferInstance
  obtain ⟨r, φ, μ, hP⟩ := perron hS
  obtain ⟨ρ, hρ, hG, w, g, h2⟩ := gap hS hP (second_eig hd K hS hW hP)
  exact abstract_final (hS.transport (psiHomeo hH1)) (hP.transport (psiHomeo hH1)) hρ
    (hG.transport (psiHomeo hH1)) (h2.transport (psiHomeo hH1)) (orthantVolume d)
    (ae_transport hH1 (ae_ne hd K hρ h2)) (killedLaw d P)
    (killed_eq_bind hH1 hPmeas hmodel (psiHomeo hH1) fun _ => rfl)

end

end

end Domains.Biology.AbsorbedDiffusionUniqueQSD

public section

namespace WantedExt.Biology.AbsorbedDiffusionUniqueQSDWanted

open MeasureTheory Filter Set Topology
open WantedExt.Biology.AbsorbedDiffusionQuasiStationaryWanted
open scoped ENNReal NNReal BigOperators BoundedContinuousFunction

/-- Under H1--H4, the absorbed diffusion comes down from infinity, has a unique QSD,
and converges to it at the sharp rate for every initial probability law on the open
orthant, with no compact-support condition. For every $\lambda>0$ some positive box
has uniformly bounded exponential exit moments over all starting points outside it.
Survival has positive probability at every finite time for every initial probability.

The QSD and rates are chosen together; the final time-set clause retains exactly the
sharpness formulation of the prerequisite existence statement. Thus $r_1$ is its
sharp rate, with a common $0<\varepsilon_0\le r_1$.
The positive dimension and measurable family of global continuous absorbed martingale
laws are explicit. Spatial infinity uses the prerequisite's sup-norm filter.

Source: Alexandru Hening, Weiwei Qi, Zhongwei Shen and Yingfei Yi,
"Quasi-stationary distributions of multi-dimensional diffusion processes",
arXiv:2102.05785, Theorems A and B, assumption H4 and the definition of $T_R$;
https://doi.org/10.48550/arXiv.2102.05785. Published as "Quasi-Stationary
Distributions of Absorbed Singular Diffusion Processes in Higher Dimensions",
J. Dyn. Differ. Equ. (2026). -/
theorem absorbedDiffusion_uniqueQSD_of_comingDownFromInfinity
    (d : ℕ) (hd : 0 < d) (a : Fin d → ℝ → ℝ)
    (b : (Fin d → ℝ) → Fin d → ℝ) (V : (Fin d → ℝ) → ℝ)
    (hH1 : DiffusionHypotheses d a) (hH2 : DriftHypotheses d b)
    (hH3 : LyapunovHypotheses d a b V)
    (hH4 : ComingDownFromInfinityHypotheses d a b V)
    (P : orthant d → Measure (Path d)) (hPmeas : Measurable P)
    (hmodel : ∀ x, IsAbsorbedDiffusionLaw d a b x (P x)) :
    (∀ lambda : ℝ, 0 < lambda → ∃ (R : ℝ) (M : ℝ≥0∞), 0 < R ∧ M < ⊤ ∧
      ∀ x : orthant d, x.val ∉ positiveBox d R →
        exponentialExitMoment d P lambda R x ≤ M) ∧
    ∃ (μ₁ : Measure (orthant d)) (r₁ ε₀ : ℝ),
      IsQSD d P μ₁ ∧ (∀ ν : Measure (orthant d), IsQSD d P ν → ν = μ₁) ∧
      0 < r₁ ∧ 0 < ε₀ ∧ ε₀ ≤ r₁ ∧
      (∀ μ : Measure (orthant d), IsProbabilityMeasure μ →
        (∀ t : ℝ≥0, 0 < killedLaw d P μ t univ) ∧
        ∀ f : orthant d →ᵇ ℝ, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          Tendsto (fun t : ℝ≥0 => Real.exp ((r₁ - ε) * t) *
            |survivalExpectation d P μ f t - ∫ y, f y ∂μ₁|) atTop (𝓝 0)) ∧
      (∃ f : orthant d →ᵇ ℝ, ∀ᵐ x ∂orthantVolume d,
        ∃ K : ℝ → Set ℝ,
          (∀ ε : ℝ, 0 < ε → ε < ε₀ → MeasurableSet (K ε) ∧ K ε ⊆ Ioi 0) ∧
          (∀ ε₁ ε₂ : ℝ, 0 < ε₁ → ε₁ < ε₂ → ε₂ < ε₀ → K ε₂ ⊆ K ε₁) ∧
          Tendsto (fun ε : ℝ => unitIntervalDensity (K ε)) (𝓝[>] 0) (𝓝 1) ∧
          (∀ ε : ℝ, 0 < ε → ε < ε₀ →
            (∀ T : ℝ, ∃ t ∈ K ε, T < t) ∧
            Tendsto (fun t : ℝ => Real.exp ((r₁ + ε) * t) *
              |survivalExpectation d P (Measure.dirac x) f t.toNNReal -
                ∫ y, f y ∂μ₁|) (atTop ⊓ Filter.principal (K ε)) atTop)) :=
  Domains.Biology.AbsorbedDiffusionUniqueQSD.main_thm d hd a b V hH1 hH2 hH3 hH4 P hPmeas hmodel

end WantedExt.Biology.AbsorbedDiffusionUniqueQSDWanted

end
