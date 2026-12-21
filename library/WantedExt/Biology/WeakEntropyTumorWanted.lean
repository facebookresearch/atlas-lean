/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

@[expose] public section

namespace WantedExt.Biology.WeakEntropyTumorWanted

open MeasureTheory Set
open scoped ContDiff ENNReal

/-- Physical space, the Euclidean space `ℝ³`. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Lebesgue measure on the spatial domain. -/
noncomputable def spatialMeasure (Ω : Set Space) : Measure Space := volume.restrict Ω

/-- Lebesgue measure on the open time interval. -/
noncomputable def timeMeasure (T : ℝ) : Measure ℝ := volume.restrict (Ioo 0 T)

/-- Space-time Lebesgue measure. -/
noncomputable def cylinderMeasure (Ω : Set Space) (T : ℝ) : Measure (ℝ × Space) :=
  (timeMeasure T).prod (spatialMeasure Ω)

/-- A smooth boundary has local smooth charts taking the domain to a half-space. -/
def HasSmoothBoundary (Ω : Set Space) : Prop :=
  ∀ x ∈ frontier Ω, ∃ e : OpenPartialHomeomorph Space Space,
    x ∈ e.source ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (e x) 0 = 0 ∧ ∀ y ∈ e.source, y ∈ Ω ↔ 0 < (e y) 0

/-- Coordinate derivative of a smooth spatial function. -/
noncomputable def spatialDeriv (i : Fin 3) (f : Space → ℝ) (x : Space) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The spatial `L²` space. -/
noncomputable abbrev SpatialL2 (Ω : Set Space) := Lp ℝ 2 (spatialMeasure Ω)

/-- Values and their three first derivatives, with the product norm. -/
noncomputable abbrev GradientGraph (Ω : Set Space) :=
  SpatialL2 Ω × (Fin 3 → SpatialL2 Ω)

/-- The continuous linear functional `(u, g) ↦ ∫ u · df + ∫ gᵢ · f` on the gradient graph; for
`df = ∂ᵢf` its kernel is the weak derivative identity `∫ u ∂ᵢf + ∫ (∂ᵢu) f = 0`. -/
noncomputable def derivativeTest (Ω : Set Space) (i : Fin 3)
    (f df : SpatialL2 Ω) : GradientGraph Ω →L[ℝ] ℝ :=
  (innerSL ℝ df).comp (ContinuousLinearMap.fst ℝ _ _) +
    (innerSL ℝ f).comp ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ _ _))

/-- The graph of the weak gradient on `Ω`, defined by `∫ u ∂ᵢf + ∫ (∂ᵢu) f = 0`
for smooth compactly supported spatial tests. No boundary trace is imposed. -/
noncomputable def sobolevGraph (Ω : Set Space) : Submodule ℝ (GradientGraph Ω) :=
  ⨅ (f : Space → ℝ) (_ : ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω)
    (hf : MemLp f 2 (spatialMeasure Ω)) (i : Fin 3)
    (hdf : MemLp (spatialDeriv i f) 2 (spatialMeasure Ω)),
    (derivativeTest Ω i (hf.toLp f) (hdf.toLp (spatialDeriv i f))).toLinearMap.ker

/-- Domain-relative `H¹`, realized as the graph of the weak gradient in a product of `L²`s. -/
noncomputable abbrev H1 (Ω : Set Space) := ↥(sobolevGraph Ω)

/-- The value component of a Sobolev graph. -/
noncomputable def valueMap (Ω : Set Space) : H1 Ω →L[ℝ] SpatialL2 Ω :=
  (ContinuousLinearMap.fst ℝ _ _).comp (sobolevGraph Ω).subtypeL

/-- The embedding of `H¹` in its continuous dual through the `L²` pairing. -/
noncomputable def dualValue (Ω : Set Space) (u : H1 Ω) : H1 Ω →L[ℝ] ℝ :=
  (innerSL ℝ (valueMap Ω u)).comp (valueMap Ω)

/-- A measurable space-time field, together with its weak spatial derivatives and an
`H¹` lift at almost every time. Slice-wise equality avoids any requirement on the
joint measurability of the chosen representatives of `Lp` equivalence classes. -/
structure SobolevField (Ω : Set Space) (T : ℝ) where
  value : ℝ × Space → ℝ
  gradient : Fin 3 → ℝ × Space → ℝ
  lift : ℝ → H1 Ω
  value_measurable : AEStronglyMeasurable value (cylinderMeasure Ω T)
  gradient_measurable : ∀ i, AEStronglyMeasurable (gradient i) (cylinderMeasure Ω T)
  value_lift : ∀ᵐ t ∂timeMeasure T,
    (fun x => value (t, x)) =ᵐ[spatialMeasure Ω] (valueMap Ω (lift t))
  gradient_lift : ∀ i, ∀ᵐ t ∂timeMeasure T,
    (fun x => gradient i (t, x)) =ᵐ[spatialMeasure Ω] ((lift t).val.snd i)

/-- Mixed `Lᵃ(0,T; Lᵇ(Ω))` membership. Slice membership guards the totalized
real-valued norm against infinite spatial norms. -/
def MixedLp (Ω : Set Space) (T : ℝ) (a b : ℝ≥0∞) (u : ℝ × Space → ℝ) : Prop :=
  AEStronglyMeasurable u (cylinderMeasure Ω T) ∧
    (∀ᵐ t ∂timeMeasure T, MemLp (fun x => u (t, x)) b (spatialMeasure Ω)) ∧
    MemLp (fun t => (eLpNorm (fun x => u (t, x)) b (spatialMeasure Ω)).toReal)
      a (timeMeasure T)

/-- `L²(0,T; H²(Ω))`: the value and each of its first weak derivatives have
square-integrable `H¹` lifts. -/
def InL2H2 (Ω : Set Space) (T : ℝ) (u : ℝ → H1 Ω) : Prop :=
  MemLp u 2 (timeMeasure T) ∧ ∃ d : Fin 3 → ℝ → H1 Ω,
    ∀ i, MemLp (d i) 2 (timeMeasure T) ∧
      ∀ᵐ t ∂timeMeasure T, valueMap Ω (d i t) = (u t).val.snd i

/-- `H¹(0,T; (H¹(Ω))')`, with a strongly measurable square-integrable dual-valued
weak time derivative. The identities are tested against every fixed `H¹` vector. -/
def InH1Dual (Ω : Set Space) (T : ℝ) (u : ℝ → H1 Ω) : Prop :=
  MemLp (fun t => dualValue Ω (u t)) 2 (timeMeasure T) ∧
    ∃ d : ℝ → (H1 Ω →L[ℝ] ℝ), MemLp d 2 (timeMeasure T) ∧
      ∀ (v : H1 Ω) (η : ℝ → ℝ),
        ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
        Integrable (fun t => dualValue Ω (u t) v * deriv η t) (timeMeasure T) ∧
        Integrable (fun t => d t v * η t) (timeMeasure T) ∧
        (∫ t, dualValue Ω (u t) v * deriv η t ∂timeMeasure T) =
          -(∫ t, d t v * η t ∂timeMeasure T)

/-- Smooth tests on the closed cylinder, allowed to meet the spatial boundary,
with zero terminal value. Global smooth functions represent their restrictions. -/
def IsTerminalTest (Ω : Set Space) (T : ℝ) (ξ : ℝ × Space → ℝ) : Prop :=
  ContDiff ℝ ∞ ξ ∧ ∀ x ∈ closure Ω, ξ (T, x) = 0

/-- Time derivative of a smooth space-time test. -/
noncomputable def testTimeDeriv (ξ : ℝ × Space → ℝ) (z : ℝ × Space) : ℝ :=
  fderiv ℝ ξ z (1, 0)

/-- Spatial pairing of a flux with a smooth test gradient. -/
noncomputable def fluxTest (J : Fin 3 → ℝ × Space → ℝ)
    (ξ : ℝ × Space → ℝ) (z : ℝ × Space) : ℝ :=
  ∑ i, J i z * fderiv ℝ ξ z (0, EuclideanSpace.single i 1)

/-- The weak balance `u_t = div J + S`, with initial value `u₀` and homogeneous
Neumann flux. Boundary tests are unrestricted; every integrated term is integrable. -/
def WeakBalance (Ω : Set Space) (T : ℝ) (u : ℝ × Space → ℝ)
    (J : Fin 3 → ℝ × Space → ℝ) (S : ℝ × Space → ℝ) (u₀ : Space → ℝ) : Prop :=
  ∀ ξ : ℝ × Space → ℝ, IsTerminalTest Ω T ξ →
    Integrable (fun z => u z * testTimeDeriv ξ z) (cylinderMeasure Ω T) ∧
    Integrable (fluxTest J ξ) (cylinderMeasure Ω T) ∧
    Integrable (fun z => S z * ξ z) (cylinderMeasure Ω T) ∧
    Integrable (fun x => u₀ x * ξ (0, x)) (spatialMeasure Ω) ∧
    (∫ z, -u z * testTimeDeriv ξ z + fluxTest J ξ z - S z * ξ z
      ∂cylinderMeasure Ω T) = ∫ x, u₀ x * ξ (0, x) ∂spatialMeasure Ω

/-- The chemical-potential identity `μ = -Δφ + β(φ) - λφ - θ` with the natural Neumann condition for
`φ`, in the weak form `∫ (μ ξ - ∇φ·∇ξ - (β(φ) - λφ - θ) ξ) = 0` for every terminal test `ξ`. -/
def WeakChemicalPotential (Ω : Set Space) (T lam : ℝ) (β : ℝ → ℝ)
    (φ μ θ : SobolevField Ω T) : Prop :=
  ∀ ξ : ℝ × Space → ℝ, IsTerminalTest Ω T ξ →
    Integrable (fun z => μ.value z * ξ z) (cylinderMeasure Ω T) ∧
    Integrable (fluxTest φ.gradient ξ) (cylinderMeasure Ω T) ∧
    Integrable (fun z => (β (φ.value z) - lam * φ.value z - θ.value z) * ξ z)
      (cylinderMeasure Ω T) ∧
    (∫ z, μ.value z * ξ z - fluxTest φ.gradient ξ z -
      (β (φ.value z) - lam * φ.value z - θ.value z) * ξ z
      ∂cylinderMeasure Ω T) = 0

/-- Conductivity `κ(θ) = 1 + θ^q`, for a real exponent `q ≥ 2`. -/
noncomputable def conductivity (q θ : ℝ) : ℝ := 1 + Real.rpow θ q

/-- Entropy flux `κ(θ) ∇θ / θ`. -/
noncomputable def entropyFlux (Ω : Set Space) (T q : ℝ) (θ : SobolevField Ω T)
    (i : Fin 3) (z : ℝ × Space) : ℝ :=
  conductivity q (θ.value z) * θ.gradient i z / θ.value z

/-- The entropy production `|∇μ|²/θ + κ(θ)|∇θ|²/θ²` from phase dissipation and heat conduction, the
lower bound in the entropy inequality. -/
noncomputable def entropyProduction (Ω : Set Space) (T q : ℝ)
    (μ θ : SobolevField Ω T) (z : ℝ × Space) : ℝ :=
  (∑ i, (μ.gradient i z) ^ 2) / θ.value z +
    conductivity q (θ.value z) * (∑ i, (θ.gradient i z) ^ 2) / (θ.value z) ^ 2

/-- The distributional entropy inequality `s_t - div J ≥ D`, including initial
entropy `log θ₀ + φ₀`. Its integrated form is `∫(-s ξ_t + J·∇ξ - D ξ) ≥ ∫ s₀ ξ(0)`.
The thermal Neumann condition is expressed through boundary-reaching tests of this flux. -/
def EntropyInequality (Ω : Set Space) (T q : ℝ) (φ μ θ : SobolevField Ω T)
    (φ₀ θ₀ : Space → ℝ) : Prop :=
  Integrable (fun z => Real.log (θ.value z) + φ.value z) (cylinderMeasure Ω T) ∧
    (∀ i, Integrable (entropyFlux Ω T q θ i) (cylinderMeasure Ω T)) ∧
    Integrable (entropyProduction Ω T q μ θ) (cylinderMeasure Ω T) ∧
    ∀ ξ : ℝ × Space → ℝ, IsTerminalTest Ω T ξ →
      (∀ z ∈ Icc 0 T ×ˢ closure Ω, 0 ≤ ξ z) →
      Integrable (fun z => (Real.log (θ.value z) + φ.value z) * testTimeDeriv ξ z)
        (cylinderMeasure Ω T) ∧
      Integrable (fluxTest (entropyFlux Ω T q θ) ξ) (cylinderMeasure Ω T) ∧
      Integrable (fun z => entropyProduction Ω T q μ θ z * ξ z)
        (cylinderMeasure Ω T) ∧
      Integrable (fun x => (Real.log (θ₀ x) + φ₀ x) * ξ (0, x)) (spatialMeasure Ω) ∧
      (∫ x, (Real.log (θ₀ x) + φ₀ x) * ξ (0, x) ∂spatialMeasure Ω) ≤
        ∫ z, -(Real.log (θ.value z) + φ.value z) * testTimeDeriv ξ z +
          fluxTest (entropyFlux Ω T q θ) ξ z - entropyProduction Ω T q μ θ z * ξ z
          ∂cylinderMeasure Ω T

/-- A weak entropy solution: `φ ∈ C([0,T]; H¹) ∩ H¹(0,T; (H¹)') ∩ L²(0,T; H²)` with `φ(0) = φ₀`,
`β(φ) ∈ L²(0,T; L²)`, `μ ∈ L²(0,T; H¹)`, `θ ∈ L²(0,T; H¹) ∩ L^∞(0,T; L¹) ∩ L^q(0,T; L^{3q})` with
`θ > 0` a.e., `σ ∈ C([0,T]; L²) ∩ L²(0,T; H¹) ∩ L^∞` with `σ(0) = σ₀`, the weak phase,
chemical-potential and nutrient equations, and the entropy inequality. The phase uses an `H¹`
continuous representative; the nutrient uses an `L²` continuous representative, so its initial value
need not belong to `H¹`. -/
structure IsWeakEntropySolution (Ω : Set Space) (T P A B C σB lam q : ℝ)
    (β h : ℝ → ℝ) (φ₀ : H1 Ω) (θ₀ : Space → ℝ) (σ₀ : SpatialL2 Ω)
    (φ μ θ σ : SobolevField Ω T) : Prop where
  phase_continuous : ContinuousOn φ.lift (Icc 0 T)
  phase_time_H1_dual : InH1Dual Ω T φ.lift
  phase_L2_H2 : InL2H2 Ω T φ.lift
  beta_L2_L2 : MixedLp Ω T 2 2 (fun z => β (φ.value z))
  chemical_L2_H1 : MemLp μ.lift 2 (timeMeasure T)
  temperature_L2_H1 : MemLp θ.lift 2 (timeMeasure T)
  temperature_Linfty_L1 : MixedLp Ω T ∞ 1 θ.value
  temperature_Lq_L3q : MixedLp Ω T (ENNReal.ofReal q) (ENNReal.ofReal (3 * q)) θ.value
  temperature_positive : ∀ᵐ z ∂cylinderMeasure Ω T, 0 < θ.value z
  nutrient_continuous : ∃ v : ℝ → SpatialL2 Ω, ContinuousOn v (Icc 0 T) ∧
    v 0 = σ₀ ∧ ∀ᵐ t ∂timeMeasure T, valueMap Ω (σ.lift t) = v t
  nutrient_L2_H1 : MemLp σ.lift 2 (timeMeasure T)
  nutrient_Linfty : MemLp σ.value ∞ (cylinderMeasure Ω T)
  phase_initial : φ.lift 0 = φ₀
  phase_equation : WeakBalance Ω T φ.value μ.gradient
    (fun z => (P * σ.value z - A) * h (φ.value z)) (valueMap Ω φ₀)
  chemical_equation : WeakChemicalPotential Ω T lam β φ μ θ
  nutrient_equation : WeakBalance Ω T σ.value σ.gradient
    (fun z => -C * σ.value z * h (φ.value z) + B * (σB - σ.value z)) σ₀
  entropy_inequality : EntropyInequality Ω T q φ μ θ (valueMap Ω φ₀) θ₀

/-- Existence of a weak entropy solution of the non-isothermal Cahn–Hilliard tumor
model on every finite time interval. All advertised regularities are clauses of
`IsWeakEntropySolution`; the temperature equation is replaced by its entropy inequality.
Growth constants are positive. Initial `H¹` and `L²` data are represented by Sobolev
and Lebesgue equivalence classes; the nutrient bounds imply its `L²` membership on a
volume-one domain. Initial temperature enters through the initial entropy term.

Source: Erica Ipocoana, "On a non-isothermal Cahn-Hilliard model for tumor growth"
(2021), Section 2, system (3.1)–(3.4), Section 3.2, Definition 3.1 and Theorem 3.1,
https://doi.org/10.48550/arXiv.2102.13615. -/
theorem_wanted exists_weakEntropySolution (Ω : Set Space)
    (hΩ_open : IsOpen Ω) (hΩ_bounded : Bornology.IsBounded Ω)
    (hΩ_smooth : HasSmoothBoundary Ω) (hΩ_volume : volume Ω = 1)
    (P A B C σB lam q cβ k φLower : ℝ) (F β h : ℝ → ℝ)
    (hP : 0 < P) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hσB : 0 < σB ∧ σB < 1) (hlam : 0 ≤ lam)
    (hF_positive : ∀ r, 0 < F r)
    (hF_deriv : ∀ r, HasDerivAt F (β r - lam * r) r)
    (hβ_monotone : Monotone β) (hβ_zero : β 0 = 0)
    (hcβ : 0 < cβ) (hk : 0 < k)
    (hβ_upper : ∀ r, |β r| ≤ cβ * (1 + F r))
    (hβ_lower : ∀ r, k * |r| ≤ |β r|)
    (hh_C1 : ContDiff ℝ 1 h) (hh_monotone : Monotone h)
    (hh_minus_one : h (-1) = 0) (hh_one : ∀ r, 1 ≤ r → h r = 1)
    (hφLower : φLower ≤ -1) (hh_lower : ∀ r, r ≤ φLower → h r = h φLower)
    (hq : 2 ≤ q) (φ₀ : H1 Ω) (θ₀ : Space → ℝ) (σ₀ : SpatialL2 Ω)
    (hφ₀_potential : Integrable (fun x => F (valueMap Ω φ₀ x)) (spatialMeasure Ω))
    (hθ₀_positive : ∀ᵐ x ∂spatialMeasure Ω, 0 < θ₀ x)
    (hθ₀_L1 : Integrable θ₀ (spatialMeasure Ω))
    (hlogθ₀_L1 : Integrable (fun x => Real.log (θ₀ x)) (spatialMeasure Ω))
    (hσ₀_bounds : ∀ᵐ x ∂spatialMeasure Ω, 0 ≤ σ₀ x ∧ σ₀ x ≤ 1) :
    ∀ T : ℝ, 0 < T → ∃ φ μ θ σ : SobolevField Ω T,
      IsWeakEntropySolution Ω T P A B C σB lam q β h φ₀ θ₀ σ₀ φ μ θ σ

end WantedExt.Biology.WeakEntropyTumorWanted
