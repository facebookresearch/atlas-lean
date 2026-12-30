/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Domain.BoundedLipschitzDomain
public import MathlibExt.Analysis.PDE.CylinderSobolev
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Time-fractional tumour growth with mechanical coupling

The weak model of Fritz, Kuttler, Rajendran, Wohlmuth and Scarabosio. The unknowns are the
signed tumour volume fraction `φ`, chemical potential `μ`, two-dimensional displacement `u`,
nutrient density `ψ` and chemotherapy density `χ`. The well-posedness statement does not assert
that arbitrary signed initial data produce volume fractions in `[0, 1]`.

The fractional initial condition is the zero trace of `g_{1-α} * (φ - φ₀)` at time zero, not a
pointwise condition on `φ 0`. Mixed boundary conditions are encoded by Sobolev traces and the
variational equations: displacement vanishes on `Γu` and has zero traction elsewhere; nutrient
and chemotherapy have zero Dirichlet traces on `Γψ` and the prescribed fluxes elsewhere.
Their Dirichlet data have already been lifted, as in the last paragraph before Remark 2 of the
source. The tumour equation has the no-flux condition for the chemical potential.

`HasSobolevTrace` describes the trace by smooth approximation in the `H¹` norm and the boundary
`L²` norm. `HasWeakDualTimeDerivative` describes a time derivative in the dual of the mixed
Dirichlet test space by its bounded distributional action. Neither definition assumes a state
equation or a conclusion of the well-posedness theorem.

## References

* M. Fritz, C. Kuttler, M. L. Rajendran, B. Wohlmuth and L. Scarabosio,
  "On a subdiffusive tumour growth model with fractional time derivative", IMA Journal of
  Applied Mathematics (2021), <https://doi.org/10.1093/imamat/hxab009>. Locators follow
  arXiv:2006.10670v2: equations (2.5), (2.10)-(2.11), Section 3.1, Definition 1 and (4.1).
-/

@[expose] public noncomputable section

namespace Domains.Biology.PopulationDynamics.SubdiffusiveTumour

open scoped ENNReal NNReal ContDiff
open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)

/-- The source's two-dimensional spatial domain, with Euclidean norm and Lebesgue measure. -/
abbrev Space := E 2

/-- One-dimensional Hausdorff measure on the whole plane. Restriction to `frontier Ω`
or a part of it gives the arc-length measure used for traces and Neumann fluxes. -/
noncomputable def surface : Measure Space := Measure.hausdorffMeasure 1

/-- The half-line fractional kernel `g_β(t) = t^(β-1) / Γ(β)` for `t > 0`, zero otherwise.
Only positive orders occur in the model, since `0 < α < 1`. Source: (2.5)-(2.6). -/
noncomputable def fractionalKernel (β t : ℝ) : ℝ :=
  if 0 < t then t ^ (β - 1) / Real.Gamma β else 0

/-- The convolution `g_{1-α} * (φ - φ₀)` with lower terminal zero, at a fixed spatial point.
The value is a Lebesgue integral; an integrand without an integral has integral zero. The weak
fractional class below requires a continuous-in-`L²` representative of this convolution.
Source: (2.5), Section 3.1 and Definition 1. -/
noncomputable def initialConvolution (α : ℝ) (φ₀ : Space → ℝ) (φ : ℝ → Space → ℝ)
    (t : ℝ) (x : Space) : ℝ :=
  ∫ s in (0 : ℝ)..t, fractionalKernel (1 - α) (t - s) * (φ s x - φ₀ x)

/-- `f` and the components of `Df` are in `L²(Ω)`, and `Df` is the weak spatial gradient of
`f`. The derivative is tested against smooth compactly supported functions in `Ω`.
Source: Section 3.1 (`H¹(Ω)`). -/
def HasSpatialGradient (Ω : Set Space) (f : Space → ℝ) (Df : Fin 2 → Space → ℝ) : Prop :=
  MemLp f 2 (volume.restrict Ω) ∧ ∀ i,
    MemLp (Df i) 2 (volume.restrict Ω) ∧ IsWeakDerivOn Ω (Pi.single i 1) f (Df i)

/-- Sobolev trace of an `H¹(Ω)` function, characterized by smooth compactly supported
approximation on ambient space. Approximants converge in `H¹(Ω)` and their restrictions
converge to `b` in `L²(∂Ω)`. Source: Section 3.1 and the trace operator in Section 4.2. -/
def HasSobolevTrace (Ω : Set Space) (f b : Space → ℝ) : Prop :=
  MemSobolevOn 1 2 Ω f ∧ MemLp b 2 (surface.restrict (frontier Ω)) ∧
    ∃ v : ℕ → Space → ℝ, (∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n)) ∧
      Tendsto (fun n => sobolevNorm 1 2 Ω (v n - f)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (v n - b) 2 (surface.restrict (frontier Ω))) atTop (𝓝 0)

/-- The mixed Dirichlet space `H¹_{0,Γ}(Ω)`: an `H¹` function whose Sobolev trace is zero
almost everywhere on `Γ`. Source: (2.11) and Section 3.1. -/
def HasZeroSobolevTrace (Ω Γ : Set Space) (f : Space → ℝ) : Prop :=
  ∃ b, HasSobolevTrace Ω f b ∧ b =ᵐ[surface.restrict Γ] 0

/-- Continuity on `[0,T]` with values in spatial `L²`, including the endpoint traces.
Source: the embedding (3.3) used for the nutrient and chemotherapy initial data. -/
def IsL2Continuous (T : ℝ) (Ω : Set Space) (f : ℝ → Space → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, MemLp (f t) 2 (volume.restrict Ω)) ∧
    ∀ t ∈ Icc 0 T,
      Tendsto (fun s => eLpNorm (f s - f t) 2 (volume.restrict Ω)) (𝓝[Icc 0 T] t) (𝓝 0)

/-- Fractional Sobolev--Bochner regularity with derivative `dφ`. The convolution has an
`L²`-continuous representative `v`, zero initial trace and weak time derivative `dφ`; all
three space-time fields are in `L²`. The equality with the convolution is only almost
everywhere, so no pointwise regularity is imposed on arbitrary representatives of `φ`.
Source: Section 3.1 and Definition 1. -/
def HasFractionalTimeDerivative (T : ℝ) (Ω : Set Space) (α : ℝ) (φ₀ : Space → ℝ)
    (φ dφ : ℝ → Space → ℝ) : Prop :=
  MemLp (Function.uncurry φ) 2 (volume.restrict (cylinder T Ω)) ∧
    MemLp (Function.uncurry dφ) 2 (volume.restrict (cylinder T Ω)) ∧
    ∃ v : ℝ → Space → ℝ,
      MemLp (Function.uncurry v) 2 (volume.restrict (cylinder T Ω)) ∧
      IsL2Continuous T Ω v ∧ v 0 =ᵐ[volume.restrict Ω] 0 ∧
      Function.uncurry v =ᵐ[volume.restrict (cylinder T Ω)]
        Function.uncurry (initialConvolution α φ₀ φ) ∧ IsWeakTimeDerivOn T Ω v dφ

/-- Smooth, compactly supported time test functions on `(0,T)`. -/
def IsTimeTest (T : ℝ) (η : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ioo 0 T

/-- A weak time derivative in `L²(0,T;(H¹_{0,Γ}(Ω))')`: the distributional time action is
bounded by the `L²(H¹)` norm on smooth time-space tests with zero trace on `Γ`.
Source: Section 3.1 and Definition 1, interpreted in the mixed-boundary variational space. -/
def HasWeakDualTimeDerivative (T : ℝ) (Ω Γ : Set Space) (f : ℝ → Space → ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ η : ℝ → Space → ℝ, IsTimeTestFunction T η →
    (∀ t, HasZeroSobolevTrace Ω Γ (η t)) →
    |∫ y in cylinder T Ω, f y.1 y.2 * timeDeriv η y.1 y.2| ≤ C * smoothL2H1Norm T Ω η

/-- Coefficients, geometry, mobilities and uptake functions of (2.10). Conditions on these
fields are separate in `Model.Assumptions`; no solution or theorem conclusion is stored. -/
structure Model where
  /-- Spatial region `Ω ⊆ ℝ²`; the domain conditions are in `Model.Assumptions`. -/
  Ω : Set Space
  /-- Displacement Dirichlet part `Γu` of the spatial boundary. -/
  Γu : Set Space
  /-- Nutrient and chemotherapy Dirichlet part `Γψ` of the spatial boundary. -/
  Γψ : Set Space
  /-- Final time `T` of the evolution. -/
  T : ℝ
  /-- Fractional time order `α` of tumour subdiffusion. -/
  α : ℝ
  /-- Shear modulus `G` of the isotropic elastic tissue. -/
  G : ℝ
  /-- Poisson ratio `ν` of the elastic tissue. -/
  ν : ℝ
  /-- Tumour energy coefficient `c` in the chemical potential. -/
  c : ℝ
  /-- Positive compositional-stress coupling `λ` in an admissible model. -/
  coupling : ℝ
  /-- Tumour proliferation rate `Nφ` associated with nutrient uptake. -/
  Nφ : ℝ
  /-- Tumour killing rate `Pφ` associated with chemotherapy uptake. -/
  Pφ : ℝ
  /-- Nutrient consumption rate `Nψ`. -/
  Nψ : ℝ
  /-- Chemotherapy degradation rate `Nχ`. -/
  Nχ : ℝ
  /-- Chemotherapy consumption rate `Pχ` associated with tumour-cell killing. -/
  Pχ : ℝ
  /-- Spatial tumour mobility `Mφ(x)`. -/
  Mφ : Space → ℝ
  /-- Spatial nutrient mobility `Mψ(x)`. -/
  Mψ : Space → ℝ
  /-- Spatial chemotherapy mobility `Mχ(x)`. -/
  Mχ : Space → ℝ
  /-- Common positive lower mobility bound `M₀` in an admissible model. -/
  M₀ : ℝ
  /-- Common upper mobility bound `M∞`, called `Mmax` here. -/
  Mmax : ℝ
  /-- Nutrient uptake function `f(φ,ψ)` of tumour fraction and nutrient density. -/
  f : ℝ → ℝ → ℝ
  /-- Chemotherapy uptake function `g(φ,χ)` of tumour fraction and drug density. -/
  g : ℝ → ℝ → ℝ
  /-- Positive upper bound `Cf` of the nonnegative nutrient uptake. -/
  Cf : ℝ
  /-- Positive upper bound `Cg` of the nonnegative chemotherapy uptake. -/
  Cg : ℝ

/-- The standing geometry and physical ranges of Section 2 and (A2), (A3), (A5): `Ω`
is a bounded connected Lipschitz planar domain; `Γu` and `Γψ` are measurable subsets of
`∂Ω` of positive arc length; `T > 0`, `0 < α < 1`, `G > 0`, `0 < ν < 1/2`; the coupling `λ`,
the four uptake rates and degradation rate `Nχ` are positive. The uptake functions are jointly
continuous on all of `ℝ²`, with `0 ≤ f ≤ Cf` and `0 ≤ g ≤ Cg` for positive `Cf`, `Cg`.
All three mobilities are continuous on `Ω` with values in `[M₀,Mmax]`, where both bounds are
positive. Finally, `λ²(1 - 2ν)/(2Gν) < c`. Connectedness is the source's domain convention;
with a positive-measure displacement Dirichlet part it excludes floating components in Korn's
inequality (3.5). The positive Poisson ratio is needed by (A5) and the energy estimate. -/
def Model.Assumptions (P : Model) : Prop :=
  IsBoundedLipschitzDomain P.Ω ∧ IsConnected P.Ω ∧
    MeasurableSet P.Γu ∧ MeasurableSet P.Γψ ∧
    P.Γu ⊆ frontier P.Ω ∧ P.Γψ ⊆ frontier P.Ω ∧
    0 < surface P.Γu ∧ 0 < surface P.Γψ ∧
    0 < P.T ∧ P.α ∈ Ioo 0 1 ∧ 0 < P.G ∧ P.ν ∈ Ioo 0 (1 / 2) ∧
    0 < P.coupling ∧ 0 < P.Nφ ∧ 0 < P.Pφ ∧ 0 < P.Nψ ∧ 0 < P.Nχ ∧ 0 < P.Pχ ∧
    0 < P.Cf ∧ 0 < P.Cg ∧ Continuous (fun z : ℝ × ℝ => P.f z.1 z.2) ∧
    Continuous (fun z : ℝ × ℝ => P.g z.1 z.2) ∧
    (∀ x y, P.f x y ∈ Icc 0 P.Cf ∧ P.g x y ∈ Icc 0 P.Cg) ∧
    0 < P.M₀ ∧ 0 < P.Mmax ∧ ContinuousOn P.Mφ P.Ω ∧ ContinuousOn P.Mψ P.Ω ∧
    ContinuousOn P.Mχ P.Ω ∧
    (∀ x ∈ P.Ω, P.Mφ x ∈ Icc P.M₀ P.Mmax ∧ P.Mψ x ∈ Icc P.M₀ P.Mmax ∧
      P.Mχ x ∈ Icc P.M₀ P.Mmax) ∧
    P.coupling ^ 2 * (1 - 2 * P.ν) / (2 * P.G * P.ν) < P.c

/-- Initial data, volume sources and Neumann fluxes. The fluxes are used only on `∂Ω \ Γψ`.
Source: (2.11), (A1) and (A4). -/
structure Data where
  /-- Initial tumour fraction `φ₀`, interpreted through the fractional initial trace. -/
  φ₀ : Space → ℝ
  /-- Initial nutrient density `ψ₀` in spatial `L²`. -/
  ψ₀ : Space → ℝ
  /-- Initial chemotherapy density `χ₀` in spatial `L²`. -/
  χ₀ : Space → ℝ
  /-- Volume nutrient source `Sψ(t,x)`. -/
  Sψ : ℝ → Space → ℝ
  /-- Volume chemotherapy source `Sχ(t,x)`. -/
  Sχ : ℝ → Space → ℝ
  /-- Nutrient normal flux on the Neumann part `∂Ω \ Γψ`. -/
  ψb : ℝ → Space → ℝ
  /-- Chemotherapy normal flux on the Neumann part `∂Ω \ Γψ`. -/
  χb : ℝ → Space → ℝ

/-- The space-time measure on the Neumann part of the nutrient/chemotherapy boundary. -/
noncomputable def Model.fluxMeasure (P : Model) : Measure (ℝ × Space) :=
  (volume.restrict (Ioo 0 P.T)).prod (surface.restrict (frontier P.Ω \ P.Γψ))

/-- Data conditions (A1) and (A4). The initial fields and sources can be signed. -/
def Data.Admissible (D : Data) (P : Model) : Prop :=
  MemLp D.φ₀ 2 (volume.restrict P.Ω) ∧ MemLp D.ψ₀ 2 (volume.restrict P.Ω) ∧
    MemLp D.χ₀ 2 (volume.restrict P.Ω) ∧
    MemLp (Function.uncurry D.Sψ) 2 (volume.restrict (cylinder P.T P.Ω)) ∧
    MemLp (Function.uncurry D.Sχ) 2 (volume.restrict (cylinder P.T P.Ω)) ∧
    MemLp (Function.uncurry D.ψb) 2 P.fluxMeasure ∧ MemLp (Function.uncurry D.χb) 2 P.fluxMeasure

/-- The five fields of the source's weak solution, with no equations assumed in the data. -/
structure State where
  /-- Time-dependent tumour fraction `φ(t,x)`. -/
  φ : ℝ → Space → ℝ
  /-- Time-dependent chemical potential `μ(t,x)`. -/
  μ : ℝ → Space → ℝ
  /-- Two-dimensional tissue displacement `u(t,x)`. -/
  u : ℝ → Space → Space
  /-- Time-dependent nutrient density `ψ(t,x)`. -/
  ψ : ℝ → Space → ℝ
  /-- Time-dependent chemotherapy density `χ(t,x)`. -/
  χ : ℝ → Space → ℝ

/-- Symmetric strain associated with a spatial displacement gradient.
Source: Section 2.1, the definition of `ε(u)` in the sentence before (2.3). -/
def symmetricGradient (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) : ℝ :=
  (A i j + A j i) / 2

/-- Divergence of a displacement from its spatial gradient. -/
def gradientDivergence (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := ∑ i, A i i

/-- The Cauchy stress `2G ε(u) + (2Gν/(1-2ν)) div(u) I + λφ I`. Source: (2.10c). -/
def Model.stress (P : Model) (φ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin 2) : ℝ :=
  2 * P.G * symmetricGradient A i j +
    if i = j then 2 * P.G * P.ν / (1 - 2 * P.ν) * gradientDivergence A + P.coupling * φ else 0

/-- Tumour proliferation minus chemotherapy killing. Source: (2.10a). -/
def Model.tumourReaction (P : Model) (φ ψ χ : ℝ) : ℝ := P.Nφ * P.f φ ψ - P.Pφ * P.g φ χ

/-- Nutrient supply minus uptake. Source: (2.10d). -/
def Model.nutrientReaction (P : Model) (S φ ψ : ℝ) : ℝ := S - P.Nψ * P.f φ ψ

/-- Chemotherapy supply minus degradation and tumour-cell consumption. Source: (2.10e). -/
def Model.chemotherapyReaction (P : Model) (S φ χ : ℝ) : ℝ :=
  -P.Nχ * χ + S - P.Pχ * P.g φ χ

/-- Spatial and time regularity of Definition 1. The nutrient/chemotherapy initial traces
are represented by `L²`-continuous fields, as in (3.3). Fractional tumour regularity is
specified separately by `HasFractionalTimeDerivative` inside `IsWeakSolution`. -/
def Model.Regularity (P : Model) (s : State) : Prop :=
  MemLp (Function.uncurry s.φ) 2 (volume.restrict (cylinder P.T P.Ω)) ∧
    MemLqSobolev 2 1 2 P.T P.Ω s.μ ∧ MemLqSobolev 2 1 2 P.T P.Ω s.ψ ∧
    MemLqSobolev 2 1 2 P.T P.Ω s.χ ∧
    (∀ i, MemLqSobolev 2 1 2 P.T P.Ω (fun t x => s.u t x i)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 P.T), HasZeroSobolevTrace P.Ω P.Γψ (s.ψ t) ∧
      HasZeroSobolevTrace P.Ω P.Γψ (s.χ t) ∧
      ∀ i, HasZeroSobolevTrace P.Ω P.Γu (fun x => s.u t x i)) ∧
    IsL2Continuous P.T P.Ω s.ψ ∧ IsL2Continuous P.T P.Ω s.χ ∧
    HasWeakDualTimeDerivative P.T P.Ω P.Γψ s.ψ ∧
    HasWeakDualTimeDerivative P.T P.Ω P.Γψ s.χ

/-- The full variational system (4.1), including all initial and mixed boundary conditions.
Spatial derivatives are weak-gradient witnesses, not classical derivatives of rough states.
Nutrient and chemotherapy time derivatives act distributionally after integration by parts
against a compactly supported time test. The trace `b` of a spatial test is used in the flux
pairing, so nonzero Neumann data are not dropped. -/
def Model.IsWeakSolution (P : Model) (D : Data) (s : State) : Prop :=
  P.Regularity s ∧ s.ψ 0 =ᵐ[volume.restrict P.Ω] D.ψ₀ ∧
    s.χ 0 =ᵐ[volume.restrict P.Ω] D.χ₀ ∧
    ∃ (dφ : ℝ → Space → ℝ) (Dμ Dψ Dχ : Fin 2 → ℝ → Space → ℝ)
        (Du : Fin 2 → Fin 2 → ℝ → Space → ℝ),
      HasFractionalTimeDerivative P.T P.Ω P.α D.φ₀ s.φ dφ ∧
      (∀ i, MemLp (Function.uncurry (Dμ i)) 2 (volume.restrict (cylinder P.T P.Ω)) ∧
        MemLp (Function.uncurry (Dψ i)) 2 (volume.restrict (cylinder P.T P.Ω)) ∧
        MemLp (Function.uncurry (Dχ i)) 2 (volume.restrict (cylinder P.T P.Ω)) ∧
        ∀ j, MemLp (Function.uncurry (Du i j)) 2 (volume.restrict (cylinder P.T P.Ω))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 P.T),
        HasSpatialGradient P.Ω (s.μ t) (fun i => Dμ i t) ∧
        HasSpatialGradient P.Ω (s.ψ t) (fun i => Dψ i t) ∧
        HasSpatialGradient P.Ω (s.χ t) (fun i => Dχ i t) ∧
        ∀ i, HasSpatialGradient P.Ω (fun x => s.u t x i) (fun j => Du i j t)) ∧
      (∀ᵐ y ∂volume.restrict (cylinder P.T P.Ω),
        s.μ y.1 y.2 = P.c * s.φ y.1 y.2 +
          P.coupling * gradientDivergence (fun i j => Du i j y.1 y.2)) ∧
      (∀ (v : Space → ℝ) (Dv : Fin 2 → Space → ℝ), HasSpatialGradient P.Ω v Dv →
        ∀ η : ℝ → ℝ, IsTimeTest P.T η →
        (∫ y in cylinder P.T P.Ω,
          (dφ y.1 y.2 * v y.2 + ∑ i, P.Mφ y.2 * Dμ i y.1 y.2 * Dv i y.2) * η y.1) =
        ∫ y in cylinder P.T P.Ω,
          P.tumourReaction (s.φ y.1 y.2) (s.ψ y.1 y.2) (s.χ y.1 y.2) * v y.2 * η y.1) ∧
      (∀ (v : Space → Space) (Dv : Fin 2 → Fin 2 → Space → ℝ),
        (∀ i, HasSpatialGradient P.Ω (fun x => v x i) (fun j => Dv i j) ∧
          HasZeroSobolevTrace P.Ω P.Γu (fun x => v x i)) →
        ∀ η : ℝ → ℝ, IsTimeTest P.T η →
        (∫ y in cylinder P.T P.Ω,
          ((∑ i, ∑ j, 2 * P.G * symmetricGradient (fun i j => Du i j y.1 y.2) i j *
            symmetricGradient (fun i j => Dv i j y.2) i j) +
            2 * P.G * P.ν / (1 - 2 * P.ν) * gradientDivergence (fun i j => Du i j y.1 y.2) *
              gradientDivergence (fun i j => Dv i j y.2)) * η y.1) =
        ∫ y in cylinder P.T P.Ω, -P.coupling * s.φ y.1 y.2 *
          gradientDivergence (fun i j => Dv i j y.2) * η y.1) ∧
      (∀ (v b : Space → ℝ) (Dv : Fin 2 → Space → ℝ), HasSpatialGradient P.Ω v Dv →
        HasSobolevTrace P.Ω v b → b =ᵐ[surface.restrict P.Γψ] 0 →
        ∀ η : ℝ → ℝ, IsTimeTest P.T η →
        ((∫ y in cylinder P.T P.Ω, -s.ψ y.1 y.2 * v y.2 * deriv η y.1) +
          ∫ y in cylinder P.T P.Ω, (∑ i, P.Mψ y.2 * Dψ i y.1 y.2 * Dv i y.2) * η y.1) =
        (∫ y in cylinder P.T P.Ω,
          P.nutrientReaction (D.Sψ y.1 y.2) (s.φ y.1 y.2) (s.ψ y.1 y.2) * v y.2 * η y.1) +
          ∫ y, D.ψb y.1 y.2 * b y.2 * η y.1 ∂P.fluxMeasure) ∧
      (∀ (v b : Space → ℝ) (Dv : Fin 2 → Space → ℝ), HasSpatialGradient P.Ω v Dv →
        HasSobolevTrace P.Ω v b → b =ᵐ[surface.restrict P.Γψ] 0 →
        ∀ η : ℝ → ℝ, IsTimeTest P.T η →
        ((∫ y in cylinder P.T P.Ω, -s.χ y.1 y.2 * v y.2 * deriv η y.1) +
          ∫ y in cylinder P.T P.Ω, (∑ i, P.Mχ y.2 * Dχ i y.1 y.2 * Dv i y.2) * η y.1) =
        (∫ y in cylinder P.T P.Ω,
          P.chemotherapyReaction (D.Sχ y.1 y.2) (s.φ y.1 y.2) (s.χ y.1 y.2) * v y.2 * η y.1) +
          ∫ y, D.χb y.1 y.2 * b y.2 * η y.1 ∂P.fluxMeasure)

/-- Sum of the five squared space-time norms on the left of (4.2). Vector displacement is
measured by the sum of the squared component `L²(H¹)` norms. -/
noncomputable def Model.energySize (P : Model) (s : State) : ℝ≥0∞ :=
  eLpNorm (Function.uncurry s.φ) 2 (volume.restrict (cylinder P.T P.Ω)) ^ 2 +
    l2H1Norm P.T P.Ω s.μ ^ 2 + (∑ i, l2H1Norm P.T P.Ω (fun t x => s.u t x i) ^ 2) +
    l2H1Norm P.T P.Ω s.ψ ^ 2 + l2H1Norm P.T P.Ω s.χ ^ 2

/-- Squared norms of initial data, volume sources and boundary fluxes in (4.2). The uptake
bounds `Cf`, `Cg` are added separately in the Wanted estimate. -/
noncomputable def Data.size (D : Data) (P : Model) : ℝ≥0∞ :=
  eLpNorm D.φ₀ 2 (volume.restrict P.Ω) ^ 2 + eLpNorm D.ψ₀ 2 (volume.restrict P.Ω) ^ 2 +
    eLpNorm D.χ₀ 2 (volume.restrict P.Ω) ^ 2 +
    eLpNorm (Function.uncurry D.Sψ) 2 (volume.restrict (cylinder P.T P.Ω)) ^ 2 +
    eLpNorm (Function.uncurry D.Sχ) 2 (volume.restrict (cylinder P.T P.Ω)) ^ 2 +
    eLpNorm (Function.uncurry D.ψb) 2 P.fluxMeasure ^ 2 +
    eLpNorm (Function.uncurry D.χb) 2 P.fluxMeasure ^ 2

/-- Equality of all five state fields almost everywhere in space-time. Source: uniqueness
in Theorem 1; values of representatives outside the cylinder are immaterial. -/
def Model.SameState (P : Model) (s r : State) : Prop :=
  Function.uncurry s.φ =ᵐ[volume.restrict (cylinder P.T P.Ω)] Function.uncurry r.φ ∧
    Function.uncurry s.μ =ᵐ[volume.restrict (cylinder P.T P.Ω)] Function.uncurry r.μ ∧
    Function.uncurry s.u =ᵐ[volume.restrict (cylinder P.T P.Ω)] Function.uncurry r.u ∧
    Function.uncurry s.ψ =ᵐ[volume.restrict (cylinder P.T P.Ω)] Function.uncurry r.ψ ∧
    Function.uncurry s.χ =ᵐ[volume.restrict (cylinder P.T P.Ω)] Function.uncurry r.χ

@[simp] theorem initialConvolution_zero_time (α : ℝ) (φ₀ : Space → ℝ)
    (φ : ℝ → Space → ℝ) (x : Space) : initialConvolution α φ₀ φ 0 x = 0 := by
  simp [initialConvolution]

@[simp] theorem initialConvolution_const (α : ℝ) (φ₀ : Space → ℝ) (t : ℝ) (x : Space) :
    initialConvolution α φ₀ (fun _ => φ₀) t x = 0 := by
  simp [initialConvolution]

theorem symmetricGradient_symmetric (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    symmetricGradient A i j = symmetricGradient A j i := by
  simp [symmetricGradient, add_comm]

end Domains.Biology.PopulationDynamics.SubdiffusiveTumour
