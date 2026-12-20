/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import MathlibExt.Geometry.Euclidean.HypersurfaceCurvature
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Bidomain model of cardiac tissue

The bidomain model treats cardiac tissue in a bounded open domain `Ω ⊆ ℝ³` as two superimposed
intracellular and extracellular continua, with potentials `ui` and `ue` and transmembrane potential
`v = ui - ue`. This file defines `IsBidomainSolution`, a weak formulation adapted from
Bendahmane and Karlsen's Definition 4.1, with homogeneous Dirichlet boundary values and initial
data for `v` only, and `bidomain_model`, the solution predicate under their standing assumptions
on the data with `p = 2`.

The declarations keep the namespace `WantedExt.Biology.BidomainModelWanted`, so their full names,
and the page linked to `bidomain_model`, are unchanged.

## References

* M. Bendahmane and K. H. Karlsen, "Analysis of a class of degenerate reaction-diffusion systems
  and the bidomain model of cardiac tissue", Networks and Heterogeneous Media 1(1) (2006),
  185–218, https://doi.org/10.3934/nhm.2006.1.185.
-/

@[expose] public section

namespace WantedExt.Biology.BidomainModelWanted

open Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open MathlibExt.Analysis.PDE.EllipticRegularityWanted

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev SpaceTime := ℝ × Space
abbrev Field := SpaceTime → ℝ
abbrev Tensor := Matrix (Fin 3) (Fin 3) ℝ

def cylinder (Ω : Set Space) (T : ℝ) : Set SpaceTime := Set.Ioo 0 T ×ˢ Ω

noncomputable def tensorApply (A : Tensor) (ξ : Space) : Space :=
  WithLp.toLp 2 (fun l => ∑ k, A l k * ξ k)

def IsCaratheodoryOn {A : Type*} [TopologicalSpace A]
    (Q : Set SpaceTime) (F : SpaceTime → A → ℝ) : Prop :=
  (∀ a, AEStronglyMeasurable (fun z => F z a) (volume.restrict Q)) ∧
    ∀ᵐ z ∂volume.restrict Q, Continuous (F z)

noncomputable def ionicPrimitive (h : SpaceTime → ℝ → ℝ) (z : SpaceTime) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, h z s

noncomputable def cubicLiminf (h : SpaceTime → ℝ → ℝ) (z : SpaceTime) : EReal :=
  liminf (fun r : ℝ => ((h z r / r ^ 3 : ℝ) : EReal)) (comap (fun r : ℝ => |r|) atTop)

noncomputable def cubicLimsup (h : SpaceTime → ℝ → ℝ) (z : SpaceTime) : EReal :=
  limsup (fun r : ℝ => ((h z r / r ^ 3 : ℝ) : EReal)) (comap (fun r : ℝ => |r|) atTop)

noncomputable def weakResidual (cm sign : ℝ) (M : SpaceTime → Tensor)
    (h : SpaceTime → ℝ → ℝ) (Iapp v : Field) (g : SpaceTime → Space)
    (ψ : ℝ → ℝ) (φ : Space → ℝ) (z : SpaceTime) : ℝ :=
  -cm * v z * deriv ψ z.1 * φ z.2 +
    sign * ψ z.1 * inner ℝ (tensorApply (M z) (g z)) (gradient φ z.2) +
    ψ z.1 * h z (v z) * φ z.2 - ψ z.1 * Iapp z * φ z.2

def IsBidomainSolution (Ω : Set Space) (T cm : ℝ)
    (M : Fin 2 → SpaceTime → Tensor) (h : SpaceTime → ℝ → ℝ)
    (Iapp : Field) (v₀ : Space → ℝ) (ui ue v : Field) : Prop :=
  let Q := cylinder Ω T
  (∀ z ∈ Q, v z = ui z - ue z) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ frontier Ω, ui (t, x) = 0 ∧ ue (t, x) = 0) ∧
  (∀ x ∈ Ω, v (0, x) = v₀ x) ∧
  MemLp ui 2 (volume.restrict Q) ∧ MemLp ue 2 (volume.restrict Q) ∧
  (∃ (f₀ : Field) (F : SpaceTime → Space),
    MemLp f₀ 2 (volume.restrict Q) ∧ MemLp F 2 (volume.restrict Q) ∧
    ∀ (ψ : ℝ → ℝ) (φ : Space → ℝ),
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo 0 T →
      IsTestFunctionOn Ω φ →
      -(∫ z in Q, v z * deriv ψ z.1 * φ z.2) =
        ∫ z in Q, ψ z.1 * (f₀ z * φ z.2 - inner ℝ (F z) (gradient φ z.2))) ∧
  ∃ g : Fin 2 → SpaceTime → Space,
    (∀ j, MemLp (g j) 2 (volume.restrict Q)) ∧
    (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      MemH10On Ω (fun x => ui (t, x)) ∧ MemH10On Ω (fun x => ue (t, x)) ∧
      ∀ l : Fin 3,
        IsWeakPartialDerivOn Ω l (fun x => ui (t, x)) (fun x => g 0 (t, x) l) ∧
        IsWeakPartialDerivOn Ω l (fun x => ue (t, x)) (fun x => g 1 (t, x) l)) ∧
    ∀ (ψ : ℝ → ℝ) (φ : Space → ℝ),
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Iio T →
      IsTestFunctionOn Ω φ →
      IntegrableOn (fun z => v z * deriv ψ z.1 * φ z.2) Q ∧
      (∀ j, IntegrableOn (fun z =>
        ψ z.1 * inner ℝ (tensorApply (M j z) (g j z)) (gradient φ z.2)) Q) ∧
      IntegrableOn (fun z => ψ z.1 * h z (v z) * φ z.2) Q ∧
      IntegrableOn (fun z => ψ z.1 * Iapp z * φ z.2) Q ∧
      IntegrableOn (fun x => v₀ x * φ x) Ω ∧
      (∫ z in Q, weakResidual cm 1 (M 0) h Iapp v (g 0) ψ φ z) =
        cm * ψ 0 * ∫ x in Ω, v₀ x * φ x ∧
      (∫ z in Q, weakResidual cm (-1) (M 1) h Iapp v (g 1) ψ φ z) =
        cm * ψ 0 * ∫ x in Ω, v₀ x * φ x

/-- The bidomain model of cardiac tissue: two superimposed intracellular and
extracellular continua occupy the same bounded open domain `Ω ⊆ ℝ³`, with `C²`
boundary, during `(0,T)`, where `T > 0` and `Q_T = (0,T) × Ω`. Their potentials
are `ui` and `ue`, and `v = ui - ue` is the transmembrane potential. With membrane
surface capacitance `cm > 0`, conductivities `Mi = M 0`, `Me = M 1`, ionic current
`h(t,x,v)` and applied current `Iapp(t,x)`, the defining equations are
`cm ∂_t v - div(Mi ∇ui) + h(t,x,v) = Iapp` and
`cm ∂_t v + div(Me ∇ue) + h(t,x,v) = Iapp` in `Q_T`.
Both potentials have homogeneous Dirichlet boundary values, and the sole initial
condition is `v(0,x) = v₀(x)`. Only `v` occurs in the time derivative, giving the
degenerate reaction–diffusion system.

The data satisfy the source's standing assumptions for `p = 2`. Both tensors are
in `L∞(Q_T)` and satisfy `(Mj ξ) · ξ ≥ CM |ξ|²` almost everywhere, for every `ξ`,
with a common `CM > 0`. The Carathéodory potentials `Mcal j` have coordinate
partials `(Mj ξ)_l` and time derivatives bounded in absolute value by
`K1 * Mcal j + f₂`, with `f₂ ∈ L¹(Q_T)`. The Carathéodory ionic current vanishes
at zero almost everywhere, has secant slopes at least `-Ch`, and its primitive
`H(t,x,r) = ∫₀ʳ h(t,x,s) ds` has time derivative bounded in absolute value by
`K2 * H + f₃`, with `f₃ ∈ L¹(Q_T)` and `Ch,K2 > 0`. At every point of `Q_T`,
`0 < liminf_{|r|→∞} h(t,x,r)/r³ ≤ limsup_{|r|→∞} h(t,x,r)/r³ ≤ Ch'`, with `Ch' > 0`.
The limits are extended-real limits along the two-sided filter `|r| → ∞`.
Carathéodory measurability uses Lebesgue almost-everywhere measurable versions;
continuity in the last argument holds almost everywhere. All derivatives in the
data assumptions are genuine derivatives, with their existence explicitly stated.

The model is a predicate on potential representatives, specified by weak equations.
The potentials and their spatial weak gradients are square integrable on `Q_T`,
and their spatial slices belong to `H¹₀(Ω)` almost every time. This encodes zero
Sobolev traces as well as the displayed zero boundary values of representatives.
The weak equations are tested against `ψ(t) φ(x)`, with
`ψ ∈ C_c∞((-∞,T))`, `φ ∈ C_c∞(Ω)`. Every paired term is required to be Lebesgue
integrable. Both equations include the initial term `cm ψ(0) ∫Ω v₀ φ`.
As in the source's Definition 4.1, the time derivative of `v` lies in
`L²(0,T; (H¹₀(Ω))′)`: `∂_t v = f₀ + div F` in the sense of distributions on `Q_T`,
tested against `ψ(t) φ(x)` with `ψ ∈ C_c∞((0,T))` and `φ ∈ C_c∞(Ω)`, for some
`f₀ ∈ L²(Q_T)` and `F ∈ L²(Q_T; ℝ³)`. There are no separate initial values or
time-derivative requirements on `ui,ue`.
The `C²` boundary is specified by existing regular local defining functions,
chosen negative on the domain side. This declaration defines the solution
predicate; it states no existence or uniqueness result.

The construction uses none of the hypotheses on the data, the source's standing assumptions,
so they are named with a leading underscore.

Source: M. Bendahmane and K. H. Karlsen, "Analysis of a class of degenerate
reaction-diffusion systems and the bidomain model of cardiac tissue", Networks
and Heterogeneous Media 1(1) (2006), 185–218,
https://doi.org/10.3934/nhm.2006.1.185, Section 1, equations (1)–(3), Section 3.1
(boundary regularity), Section 3.2, conditions (22)–(26) and Remark 3.2 (`p = 2`), and
Section 4, Definition 4.1 (weak solution; the source tests against
`φⱼ ∈ L²(0,T; H¹₀(Ω))` and states `v(0) = v₀`, where the equations here are tested
against `ψ(t) φ(x)` and carry the initial term). -/
public def bidomain_model
    (Ω : Set Space) (T cm CM K1 Ch K2 Ch' : ℝ)
    (M : Fin 2 → SpaceTime → Tensor) (Mcal : Fin 2 → SpaceTime → Space → ℝ)
    (h : SpaceTime → ℝ → ℝ) (Iapp : Field) (v₀ : Space → ℝ) (f₂ f₃ : Field)
    (_hΩopen : IsOpen Ω) (_hΩbounded : Bornology.IsBounded Ω)
    (_hΩboundary : ∀ p ∈ frontier Ω, ∃ ρ : Space → ℝ,
      EuclideanGeometry.IsLocalDefiningFunction (frontier Ω) ρ p ∧
      ∀ᶠ x in 𝓝 p, x ∈ Ω ↔ ρ x < 0)
    (_hT : 0 < T) (_hcm : 0 < cm) (_hCM : 0 < CM)
    (_hCh : 0 < Ch) (_hK2 : 0 < K2) (_hCh' : 0 < Ch')
    (_hMbounded : ∀ j l k, MemLp (fun z => M j z l k) ⊤
      (volume.restrict (cylinder Ω T)))
    (_hMcoercive : ∀ j, ∀ᵐ z ∂volume.restrict (cylinder Ω T), ∀ ξ : Space,
      CM * ‖ξ‖ ^ 2 ≤ inner ℝ (tensorApply (M j z) ξ) ξ)
    (_hMcaratheodory : ∀ j, IsCaratheodoryOn (cylinder Ω T) (Mcal j))
    (_hf₂ : IntegrableOn f₂ (cylinder Ω T))
    (_hMderivatives : ∀ j, ∀ᵐ z ∂volume.restrict (cylinder Ω T), ∀ ξ : Space,
      (∀ l : Fin 3, HasDerivAt
        (fun s : ℝ => Mcal j z (ξ + s • EuclideanSpace.single l (1 : ℝ)))
        (tensorApply (M j z) ξ l) 0) ∧
      ∃ a : ℝ, HasDerivAt (fun t => Mcal j (t, z.2) ξ) a z.1 ∧
        |a| ≤ K1 * Mcal j z ξ + f₂ z)
    (_hhcaratheodory : IsCaratheodoryOn (cylinder Ω T) h)
    (_hhzero : ∀ᵐ z ∂volume.restrict (cylinder Ω T), h z 0 = 0)
    (_hhsecant : ∀ᵐ z ∂volume.restrict (cylinder Ω T), ∀ r s : ℝ, r ≠ s →
      -Ch ≤ (h z r - h z s) / (r - s))
    (_hf₃ : IntegrableOn f₃ (cylinder Ω T))
    (_hHderivative : ∀ᵐ z ∂volume.restrict (cylinder Ω T), ∀ r : ℝ,
      ∃ a : ℝ, HasDerivAt (fun t => ionicPrimitive h (t, z.2) r) a z.1 ∧
        |a| ≤ K2 * ionicPrimitive h z r + f₃ z)
    (_hhcubic : ∀ z ∈ cylinder Ω T,
      0 < cubicLiminf h z ∧ cubicLiminf h z ≤ cubicLimsup h z ∧
        cubicLimsup h z ≤ (Ch' : EReal)) :
    {model : Field → Field → Field → Prop // ∀ ui ue v,
      model ui ue v ↔ IsBidomainSolution Ω T cm M h Iapp v₀ ui ue v} :=
  ⟨IsBidomainSolution Ω T cm M h Iapp v₀, fun _ _ _ => Iff.rfl⟩

end WantedExt.Biology.BidomainModelWanted
