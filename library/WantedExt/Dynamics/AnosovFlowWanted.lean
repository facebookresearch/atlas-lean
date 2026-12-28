/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Anosov flows and their hyperbolic cotangent splitting

A smooth flow `φ_t = e^{tX}` on a closed manifold `M` is an Anosov flow when the tangent bundle
splits continuously and invariantly as `TM = E₀ ⊕ E_s ⊕ E_u`, with `E₀` the flow direction, `E_s`
uniformly exponentially contracted and `E_u` uniformly exponentially expanded. The annihilators
of the sums of two of the three subbundles give the dual splitting `T*M = E₀* ⊕ E_s* ⊕ E_u*`.

This file defines Anosov flows on a closed manifold `M` modeled on a finite-dimensional real
normed space, for a smooth Riemannian metric `g` given as a `ContMDiffRiemannianMetric`, and the
dual cotangent splitting. It states that the definition does not depend on `g`, and that the
annihilators of a splitting of the tangent space form a splitting of the cotangent space.

The flow is characterized, not constructed, as the geodesic flows of
`MathlibExt.Geometry.Manifold.Riemannian.GeodesicFlow` are: `IsFlowOf X φ` says that `φ 0` is
the identity, that `φ` satisfies the group law and that every orbit is an integral curve of `X`.
On a closed manifold the flow of a smooth vector field exists, is unique and is smooth; these
classical facts are not formalized here, and no smoothness of `φ` is assumed. The differential
`dφ_t(x)` is `mfderiv I I (φ t) x`.

A subbundle is a choice of subspace `V x` of each tangent space `T_x M`. It is continuous when,
near every point, it is spanned by finitely many linearly independent continuous local sections
of `TM`, the usual notion of a continuous subbundle.

## References

* [S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*
  (Sections 2.1 and 3.1)][dyatlov2016dynamical]
-/

@[expose] public section

set_option autoImplicit false

open Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace MathlibExt.Dynamics.AnosovFlowWanted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The length `|v|_x = √(g_x(v, v))` of a tangent vector `v ∈ T_x M` for a smooth Riemannian
metric `g`.

Source: introduced here, for the norms `|•|_y` of
[S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*
(Section 2.1)][dyatlov2016dynamical]. -/
def tangentNorm (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M)
    (v : TangentSpace I x) : ℝ :=
  Real.sqrt (g.inner x v v)

/-- A subbundle `V` of the tangent bundle, a subspace `V x` of each tangent space `T_x M`, is
continuous when every point has a neighbourhood `U` and finitely many sections `σ_1, …, σ_k` of
`TM`, continuous on `U`, such that at every `x ∈ U` the vectors `σ_1(x), …, σ_k(x)` are linearly
independent and span `V x`.

Source: introduced here, for the continuous decomposition of
[S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*
(Section 2.1)][dyatlov2016dynamical]. -/
def IsContinuousSubbundle (V : (x : M) → Submodule ℝ (TangentSpace I x)) : Prop :=
  ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ k : ℕ, ∃ σ : Fin k → (x : M) → TangentSpace I x,
    (∀ i, ContinuousOn (fun x : M ↦ (⟨x, σ i x⟩ : TangentBundle I M)) U) ∧
      ∀ x ∈ U, LinearIndependent ℝ (fun i ↦ σ i x) ∧
        Submodule.span ℝ (Set.range fun i ↦ σ i x) = V x

/-- `φ : ℝ → M → M` is the flow `φ_t = e^{tX}` of a vector field `X`: `φ_0` is the identity,
`φ_{t+s} = φ_t ∘ φ_s`, and every orbit `t ↦ φ_t(x)` is an integral curve of `X`.

Source: [S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal
analysis* (Section 2.1)][dyatlov2016dynamical]. -/
structure IsFlowOf (X : (x : M) → TangentSpace I x) (φ : ℝ → M → M) : Prop where
  /-- The flow at time `0` is the identity. -/
  map_zero : ∀ x, φ 0 x = x
  /-- The group law `φ_{t+s} = φ_t ∘ φ_s`. -/
  map_add : ∀ (t s : ℝ) (x : M), φ (t + s) x = φ t (φ s x)
  /-- Every orbit is an integral curve of `X`. -/
  isMIntegralCurve : ∀ x, IsMIntegralCurve (fun t ↦ φ t x) X

/-- An Anosov splitting of the tangent bundle for a flow `φ` of `X` and a metric `g`: three
continuous subbundles `E₀, E_s, E_u` with `T_x M = E₀(x) ⊕ E_s(x) ⊕ E_u(x)` and
`E₀(x) = ℝ X(x)`, `dim E_s(x) ≥ 1` and `dim E_u(x) ≥ 1` at every `x`, invariant under the
differentials, `dφ_t(x)(E_s(x)) = E_s(φ_t(x))` and `dφ_t(x)(E_u(x)) = E_u(φ_t(x))`, and with
constants `C ≥ 1` and `θ > 0` such that for all `x ∈ M` and `t ≥ 0`,
`|dφ_t(x) v| ≤ C e^{-θ t} |v|` for `v ∈ E_s(x)` and `|dφ_{-t}(x) v| ≤ C e^{-θ t} |v|` for
`v ∈ E_u(x)`.

Source: [S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal
analysis* (Section 2.1, (2.1))][dyatlov2016dynamical]. The source does not require `E_s` and
`E_u` to be nonzero, nor `C ≥ 1`. -/
def IsAnosovSplitting (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (X : (x : M) → TangentSpace I x) (φ : ℝ → M → M)
    (E₀ Es Eu : (x : M) → Submodule ℝ (TangentSpace I x)) : Prop :=
  IsContinuousSubbundle E₀ ∧ IsContinuousSubbundle Es ∧ IsContinuousSubbundle Eu ∧
    (∀ x, IsCompl (E₀ x) (Es x ⊔ Eu x) ∧ Disjoint (Es x) (Eu x)) ∧
    (∀ x, E₀ x = Submodule.span ℝ {X x}) ∧
    (∀ x, 1 ≤ Module.finrank ℝ (Es x) ∧ 1 ≤ Module.finrank ℝ (Eu x)) ∧
    (∀ (x : M) (t : ℝ), (Es x).map (mfderiv I I (φ t) x).toLinearMap = Es (φ t x) ∧
      (Eu x).map (mfderiv I I (φ t) x).toLinearMap = Eu (φ t x)) ∧
    ∃ C θ : ℝ, 1 ≤ C ∧ 0 < θ ∧ ∀ (x : M) (t : ℝ), 0 ≤ t →
      (∀ v ∈ Es x, tangentNorm g (φ t x) (mfderiv I I (φ t) x v) ≤
        C * Real.exp (-(θ * t)) * tangentNorm g x v) ∧
      (∀ v ∈ Eu x, tangentNorm g (φ (-t) x) (mfderiv I I (φ (-t)) x v) ≤
        C * Real.exp (-(θ * t)) * tangentNorm g x v)

/-- **Anosov flow.** Let `M` be a closed (compact, boundaryless) smooth manifold of dimension
`n ≥ 3` with a smooth Riemannian metric `g`, and let `X` be a smooth vector field on `M` that
vanishes nowhere, with flow `φ_t = e^{tX}`. The flow is an Anosov flow when the tangent bundle has
an Anosov splitting `TM = E₀ ⊕ E_s ⊕ E_u`: continuous subbundles with `E₀(x) = ℝ X(x)`,
`dim E_s ≥ 1` and `dim E_u ≥ 1`, invariant under the differentials `dφ_t`, and with constants
`C ≥ 1` and `θ > 0` such that `|dφ_t(x) v| ≤ C e^{-θ t} |v|` for `v ∈ E_s(x)` and
`|dφ_{-t}(x) v| ≤ C e^{-θ t} |v|` for `v ∈ E_u(x)`, for all `x ∈ M` and `t ≥ 0`.

Source: [S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal
analysis* (Section 2.1, (2.1))][dyatlov2016dynamical]. The source does not state that `X`
vanishes nowhere, that `E_s` and `E_u` are nonzero, or that `C ≥ 1`; on a nonempty `M`,
`dim E_s ≥ 1` and `dim E_u ≥ 1` already force `n ≥ 3`. -/
def IsAnosovFlow (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (X : (x : M) → TangentSpace I x) (φ : ℝ → M → M) : Prop :=
  CompactSpace M ∧ BoundarylessManifold I M ∧ 3 ≤ Module.finrank ℝ E ∧
    ContMDiff I I.tangent ∞ (fun x : M ↦ (⟨x, X x⟩ : TangentBundle I M)) ∧
    (∀ x, X x ≠ 0) ∧ IsFlowOf X φ ∧
    ∃ E₀ Es Eu : (x : M) → Submodule ℝ (TangentSpace I x), IsAnosovSplitting g X φ E₀ Es Eu

/-- The neutral part `E₀*(x) = (E_s(x) ⊕ E_u(x))^⊥` of the dual of a splitting
`T_x M = E₀(x) ⊕ E_s(x) ⊕ E_u(x)`: the covectors that vanish on `E_s(x)` and `E_u(x)`.

Source: [S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal
analysis* (Section 3.1)][dyatlov2016dynamical]: `E₀*` is dual to `E₀`. -/
def cotangentNeutral (Es Eu : (x : M) → Submodule ℝ (TangentSpace I x)) (x : M) :
    Submodule ℝ (Module.Dual ℝ (TangentSpace I x)) :=
  (Es x ⊔ Eu x).dualAnnihilator

/-- The stable part `E_s*(x) = (E₀(x) ⊕ E_s(x))^⊥` of the dual of a splitting
`T_x M = E₀(x) ⊕ E_s(x) ⊕ E_u(x)`: the covectors that vanish on `E₀(x)` and `E_s(x)`.

Source: [S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal
analysis* (Section 3.1)][dyatlov2016dynamical]: `E_s*` is dual to `E_u`. -/
def cotangentStable (E₀ Es : (x : M) → Submodule ℝ (TangentSpace I x)) (x : M) :
    Submodule ℝ (Module.Dual ℝ (TangentSpace I x)) :=
  (E₀ x ⊔ Es x).dualAnnihilator

/-- The unstable part `E_u*(x) = (E₀(x) ⊕ E_u(x))^⊥` of the dual of a splitting
`T_x M = E₀(x) ⊕ E_s(x) ⊕ E_u(x)`: the covectors that vanish on `E₀(x)` and `E_u(x)`.

Source: [S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal
analysis* (Section 3.1)][dyatlov2016dynamical]: `E_u*` is dual to `E_s`. -/
def cotangentUnstable (E₀ Eu : (x : M) → Submodule ℝ (TangentSpace I x)) (x : M) :
    Submodule ℝ (Module.Dual ℝ (TangentSpace I x)) :=
  (E₀ x ⊔ Eu x).dualAnnihilator

/-- **The Anosov property does not depend on the metric.** On a closed manifold, a flow is an
Anosov flow for one smooth Riemannian metric exactly when it is one for any other: any two such
metrics are uniformly equivalent, which changes only the constant `C`.

Source: [S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal
analysis* (Section 2.1)][dyatlov2016dynamical]. The source fixes a smooth metric; it does not
prove this independence. -/
public theorem_wanted isAnosovFlow_iff_of_metrics [FiniteDimensional ℝ E]
    (g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (X : (x : M) → TangentSpace I x) (φ : ℝ → M → M) :
    IsAnosovFlow g₁ X φ ↔ IsAnosovFlow g₂ X φ

-- This statement binds its own `M`: a wanted statement drops every section condition that its type
-- does not mention.
/-- **The dual cotangent splitting.** Let `M` be a smooth manifold modeled on a finite-dimensional
real normed space. If `T_x M = E₀(x) ⊕ E_s(x) ⊕ E_u(x)`, then the cotangent space splits as
`T_x^* M = E₀*(x) ⊕ E_s*(x) ⊕ E_u*(x)`, where `E₀*(x)`, `E_s*(x)` and `E_u*(x)` are the
annihilators of `E_s(x) ⊕ E_u(x)`, `E₀(x) ⊕ E_s(x)` and `E₀(x) ⊕ E_u(x)`. This is linear algebra
in `T_x M`: smoothness and finite dimension belong to the source's setting and are not needed.

Source: [S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal
analysis* (Section 3.1)][dyatlov2016dynamical]. -/
public theorem_wanted cotangent_isCompl_and_disjoint [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (E₀ Es Eu : (x : M) → Submodule ℝ (TangentSpace I x)) (x : M)
    (h : IsCompl (E₀ x) (Es x ⊔ Eu x) ∧ Disjoint (Es x) (Eu x)) :
    IsCompl (cotangentNeutral Es Eu x) (cotangentStable E₀ Es x ⊔ cotangentUnstable E₀ Eu x) ∧
      Disjoint (cotangentStable E₀ Es x) (cotangentUnstable E₀ Eu x)

end MathlibExt.Dynamics.AnosovFlowWanted
