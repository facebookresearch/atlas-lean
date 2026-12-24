/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The first jet bundle of a fibered manifold

A fibered manifold is a surjective submersion `π : E → M` of smooth manifolds. Two local smooth
sections `φ` and `ψ` of `π` defined near a point `x` of the base are `1`-equivalent at `x` when
`φ x = ψ x` and their tangent maps at `x` agree. The equivalence class of `φ` is its `1`-jet
`j¹ₓ φ`, the set of all `1`-jets is the first jet bundle `J¹E`, and `j¹ₓ φ ↦ x` and `j¹ₓ φ ↦ φ x`
are its source and target projections. The first prolongation of a smooth section `φ : U → E`
over an open set `U` of the base is `x ↦ j¹ₓ φ`.

Manifolds are modelled on real normed spaces through models with corners, as in Mathlib. A local
section is a function `M → E` with an open domain containing the point, smooth on the domain and a
section of `π` there; its values off the domain play no role (`oneEquivalent_of_eventuallyEq`).
Tangent maps are Mathlib's `mfderiv`. The tangent maps of two local sections with the same value
`φ x = ψ x` are compared through Mathlib's identification `tangentSpaceCast` of the tangent spaces
of `E` at the two equal points.

## Main definitions

* `IsFiberedManifold IE IM π`: `π : E → M` is a surjective `C^∞` submersion of `C^∞` manifolds
  without boundary, separable and Hausdorff, with finite-dimensional models, a base of dimension
  `m ≥ 1` and fibers of dimension `r ≥ 1`.
* `LocalSection IE IM π x`: a local smooth section of `π` on an open neighbourhood of `x`.
* `LocalSection.OneEquivalent`: `1`-equivalence at `x`, the same value and the same tangent map.
* `OneJet IE IM π x` and `FirstJetBundle IE IM π`: the `1`-jets at `x` and the first jet bundle.
* `FirstJetBundle.sourceProj`, `FirstJetBundle.targetProj`: the projections to `M` and to `E`.
* `FirstJetBundle.prolongation`: the first prolongation `j¹φ` of a smooth section `φ` over an
  open set.

## Main results

* `LocalSection.oneEquivalent_equivalence`: `1`-equivalence is an equivalence relation.
* `LocalSection.oneEquivalent_of_eventuallyEq`: local sections that agree near `x` are
  `1`-equivalent at `x`, so a `1`-jet depends only on the germ of the section.
* `LocalSection.jet_eq_jet_iff`: two local sections have the same `1`-jet at `x` exactly when they
  have the same value and the same tangent map at `x`; `FirstJetBundle.exists_jet_eq`: every point
  of `J¹E` is the `1`-jet of a local section.
* `LocalSection.mfderiv_proj_mfderiv`: for a fibered manifold, the tangent map of a local
  section at `x` is a right inverse of the tangent map of `π` at its value; it holds whenever `π`
  is differentiable there (`LocalSection.mfderiv_proj_mfderiv_of_mdifferentiableAt`).
* `FirstJetBundle.sourceProj_prolongation`, `FirstJetBundle.targetProj_prolongation`: `j¹φ` is
  a section of the source projection over `U` lying over `φ`.

## Not covered

The smooth manifold structure of `J¹E` given by the adapted coordinates `(x^μ, u^a, u^a_μ)`, of
dimension `m + r + m r`, its affine bundle structure over `E` modelled on `π^* T^* M ⊗ V E`, the
smoothness of `j¹φ`, and the first prolongation of projectable vector fields are not stated here.

## References

* [I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*
  (§1.1 p. 4, Lemma 2.2 and Definition 2.4 p. 11, §12.2 p. 117, §12.5 pp. 118–119 and
  §12.16 pp. 124–125)][kolar1993natural]
-/

@[expose] public section

open scoped Manifold ContDiff
open Filter Topology

namespace Manifold

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EE : Type u} [NormedAddCommGroup EE] [NormedSpace ℝ EE] {HE : Type*} [TopologicalSpace HE]
  {E : Type*} [TopologicalSpace E] [ChartedSpace HE E]

variable (IE : ModelWithCorners ℝ EE HE) (IM : ModelWithCorners ℝ EM HM)

/-- **Fibered manifold.** A map `π : E → M` is a fibered manifold when `M` and `E` are smooth
(`C^∞`) manifolds without boundary, separable Hausdorff spaces with finite-dimensional models,
`M` modelled on `EM` and `E` on `EE`, with `m = dim EM ≥ 1` and fiber dimension
`r = dim EE - dim EM ≥ 1`, and `π` is a surjective `C^∞` submersion. A submersion is taken in
Mathlib's sense (`IsSubmersion`): near every point of `E` there are charts of `E` and of `M` in
which `π` is the projection `(u, v) ↦ u` of `EM × F` onto `EM`, for a complement `F`.

Source: [I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*
(§1.1, p. 4, Lemma 2.2 and Definition 2.4, p. 11)][kolar1993natural], which puts no bound on
the dimensions; the bounds `m ≥ 1` and `r ≥ 1` are added here. -/
structure IsFiberedManifold (π : E → M) : Prop where
  /-- The base is a Hausdorff space. -/
  t2Space_base : T2Space M
  /-- The total space is a Hausdorff space. -/
  t2Space_total : T2Space E
  /-- The base is separable. -/
  separableSpace_base : TopologicalSpace.SeparableSpace M
  /-- The total space is separable. -/
  separableSpace_total : TopologicalSpace.SeparableSpace E
  /-- The base is a smooth manifold. -/
  isManifold_base : IsManifold IM ∞ M
  /-- The total space is a smooth manifold. -/
  isManifold_total : IsManifold IE ∞ E
  /-- The base has no boundary. -/
  boundaryless_base : IM.Boundaryless
  /-- The total space has no boundary. -/
  boundaryless_total : IE.Boundaryless
  /-- The base is finite-dimensional. -/
  finiteDimensional_base : FiniteDimensional ℝ EM
  /-- The total space is finite-dimensional. -/
  finiteDimensional_total : FiniteDimensional ℝ EE
  /-- The base has dimension `m ≥ 1`. -/
  one_le_finrank_base : 1 ≤ Module.finrank ℝ EM
  /-- The fibers have dimension `r ≥ 1`. -/
  finrank_base_lt_finrank_total : Module.finrank ℝ EM < Module.finrank ℝ EE
  /-- The projection is a smooth submersion. -/
  isSubmersion : IsSubmersion IE IM ∞ π
  /-- The projection is surjective. -/
  surjective : Function.Surjective π

/-- **Local smooth section through a point.** A local smooth section of `π : E → M` at `x : M` is
an open set `U` of `M` containing `x` and a map `φ` that is smooth (`C^∞`) on `U` with
`π (φ y) = y` for every `y ∈ U`. The map is given on all of `M`; only its values on `U` are
constrained.

Source: [I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*
(Definition 2.4, p. 11, and §12.16, p. 124)][kolar1993natural]. -/
structure LocalSection (π : E → M) (x : M) where
  /-- The section, as a map on all of `M`. -/
  toFun : M → E
  /-- The open set on which it is a smooth section. -/
  domain : Set M
  /-- The domain is open. -/
  isOpen_domain : IsOpen domain
  /-- The domain contains `x`. -/
  mem_domain : x ∈ domain
  /-- The section is smooth on its domain. -/
  contMDiffOn : ContMDiffOn IM IE ∞ toFun domain
  /-- The section is a section of `π` on its domain. -/
  proj_toFun : ∀ y ∈ domain, π (toFun y) = y

variable {IE IM} {π : E → M} {x : M}

namespace LocalSection

/-- **`1`-equivalence of local sections.** Two local smooth sections `φ` and `ψ` of `π` at `x`
are `1`-equivalent at `x` when `φ x = ψ x` and their tangent maps at `x` agree,
`T_x φ = T_x ψ : T_x M → T_{φ x} E`. The tangent maps are Mathlib's `mfderiv`; `T_x ψ`, a map into
the tangent space of `E` at `ψ x`, is compared with `T_x φ` through Mathlib's identification
`tangentSpaceCast` of the tangent spaces of `E` at the equal points `φ x` and `ψ x`.

Source: [I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*
(§12.2, p. 117, the proposition of §12.5, p. 118, and §12.16, p. 125)][kolar1993natural]. -/
def OneEquivalent (φ ψ : LocalSection IE IM π x) : Prop :=
  φ.toFun x = ψ.toFun x ∧
    mfderiv IM IE ψ.toFun x =
      (tangentSpaceCast IE (φ.toFun x) (ψ.toFun x) :
        TangentSpace IE (φ.toFun x) →L[ℝ] TangentSpace IE (ψ.toFun x)) ∘L mfderiv IM IE φ.toFun x

/-- **`1`-equivalence is an equivalence relation.** For local smooth sections of `π` at `x`,
`1`-equivalence at `x` is reflexive, symmetric and transitive.

Source: [I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*
(§12.2, p. 117)][kolar1993natural]. -/
theorem oneEquivalent_equivalence :
    Equivalence (OneEquivalent (IE := IE) (IM := IM) (π := π) (x := x)) where
  refl _ := ⟨rfl, ContinuousLinearMap.ext fun _ => rfl⟩
  symm h := ⟨h.1.symm, ContinuousLinearMap.ext fun v => (DFunLike.congr_fun h.2 v).symm⟩
  trans h h' := ⟨h.1.trans h'.1, ContinuousLinearMap.ext fun v =>
    (DFunLike.congr_fun h'.2 v).trans (DFunLike.congr_fun h.2 v)⟩

-- The `1`-equivalence relation as a setoid on the local smooth sections of `π` at `x`.
instance setoid (IE : ModelWithCorners ℝ EE HE) (IM : ModelWithCorners ℝ EM HM) (π : E → M)
    (x : M) : Setoid (LocalSection IE IM π x) :=
  ⟨OneEquivalent, oneEquivalent_equivalence⟩

/-- **A `1`-jet depends only on the germ.** Two local smooth sections of `π` at `x` that agree on
a neighbourhood of `x` are `1`-equivalent at `x`.

Source: [I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*
(§12.2, p. 117)][kolar1993natural]. -/
theorem oneEquivalent_of_eventuallyEq (φ ψ : LocalSection IE IM π x)
    (h : φ.toFun =ᶠ[𝓝 x] ψ.toFun) : φ.OneEquivalent ψ := by
  refine ⟨h.eq_of_nhds, ContinuousLinearMap.ext fun v => ?_⟩
  exact (DFunLike.congr_fun h.symm.mfderiv_eq v).trans rfl

/-- **The tangent map of a local section is a right inverse of the tangent map of `π`, for `π`
differentiable at the value.** Let `φ` be a local smooth section of `π : E → M` at `x`, with `π`
differentiable at `φ x`. Then `T_{φ x} π (T_x φ v) = v` for every tangent vector `v` of `M` at `x`,
the tangent spaces of `M` at the equal points `π (φ x)` and `x` being identified by
`tangentSpaceCast`.

Source: derived here. -/
theorem mfderiv_proj_mfderiv_of_mdifferentiableAt (φ : LocalSection IE IM π x)
    (hπ : MDifferentiableAt IE IM π (φ.toFun x)) (v : TangentSpace IM x) :
    mfderiv IE IM π (φ.toFun x) (mfderiv IM IE φ.toFun x v) =
      tangentSpaceCast IM x (π (φ.toFun x)) v := by
  have hU : φ.domain ∈ 𝓝 x := φ.isOpen_domain.mem_nhds φ.mem_domain
  have hφ : MDifferentiableAt IM IE φ.toFun x :=
    (φ.contMDiffOn.contMDiffAt hU).mdifferentiableAt (by simp)
  have heq : (π ∘ φ.toFun) =ᶠ[𝓝 x] id := by
    filter_upwards [hU] with y hy using φ.proj_toFun y hy
  have h := congrArg (fun L => L v) (mfderiv_comp x hπ hφ)
  rw [heq.mfderiv_eq, mfderiv_id] at h
  exact h.symm

/-- **The tangent map of a local section is a right inverse of the tangent map of `π`.** Let
`π : E → M` be a fibered manifold and `φ` a local smooth section of `π` at `x`. Then
`T_{φ x} π (T_x φ v) = v` for every tangent vector `v` of `M` at `x`, the tangent spaces of `M` at
the equal points `π (φ x)` and `x` being identified by `tangentSpaceCast`: `T_{φ x} π ∘ T_x φ` is
the identity of `T_x M`.

Source: [I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*
(§12.16, p. 125)][kolar1993natural]. -/
theorem mfderiv_proj_mfderiv (hπ : IsFiberedManifold IE IM π)
    (φ : LocalSection IE IM π x) (v : TangentSpace IM x) :
    mfderiv IE IM π (φ.toFun x) (mfderiv IM IE φ.toFun x v) =
      tangentSpaceCast IM x (π (φ.toFun x)) v :=
  φ.mfderiv_proj_mfderiv_of_mdifferentiableAt
    ((hπ.isSubmersion.contMDiff (φ.toFun x)).mdifferentiableAt (by simp)) v

end LocalSection

variable (IE IM) in
/-- **`1`-jet at a point.** The `1`-jets of `π : E → M` at `x : M` are the classes of the local
smooth sections of `π` at `x` under `1`-equivalence at `x`; the class `j¹ₓ φ` of `φ` is its
`1`-jet at `x`.

Source: [I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*
(§12.2, p. 117, and §12.16, p. 124)][kolar1993natural]. -/
abbrev OneJet (π : E → M) (x : M) : Type _ :=
  Quotient (LocalSection.setoid IE IM π x)

variable (IE IM) in
/-- **First jet bundle.** The first jet bundle `J¹E` of `π : E → M` is the set of all `1`-jets
of local smooth sections of `π`, each with the point of `M` at which it is taken: the pairs of a
point `x : M` and a `1`-jet at `x`.

Source: [I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*
(§12.16, p. 124)][kolar1993natural]. -/
def FirstJetBundle (π : E → M) : Type _ :=
  Σ x : M, OneJet IE IM π x

/-- **The `1`-jet of a local section.** The `1`-jet `j¹ₓ φ` of a local smooth section `φ` of `π`
at `x`, as a point of the first jet bundle over `x`.

Source: [I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*
(§12.2, p. 117, and §12.16, p. 124)][kolar1993natural]. -/
def LocalSection.jet (φ : LocalSection IE IM π x) : FirstJetBundle IE IM π :=
  ⟨x, Quotient.mk _ φ⟩

/-- **Two local sections have the same `1`-jet exactly when they are `1`-equivalent.** For local
smooth sections `φ` and `ψ` of `π` at `x`, `j¹ₓ φ = j¹ₓ ψ` if and only if `φ x = ψ x` and
`T_x φ = T_x ψ`.

Source: [I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*
(§12.2, p. 117)][kolar1993natural]. -/
theorem LocalSection.jet_eq_jet_iff {φ ψ : LocalSection IE IM π x} :
    φ.jet = ψ.jet ↔ φ.OneEquivalent ψ := by
  constructor
  · intro h
    have h' := (Sigma.mk.inj_iff.1 h).2
    exact Quotient.exact (eq_of_heq h')
  · intro h
    exact congrArg (Sigma.mk x) (Quotient.sound h)

namespace FirstJetBundle

/-- **Source projection.** The source projection `π₁ : J¹E → M` sends the `1`-jet `j¹ₓ φ` to the
point `x`.

Source: [I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*
(§12.2, p. 117)][kolar1993natural]. -/
def sourceProj (j : FirstJetBundle IE IM π) : M :=
  j.1

/-- **Target projection.** The target projection `π₁,₀ : J¹E → E` sends the `1`-jet `j¹ₓ φ` to
the point `φ x`.

Source: [I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*
(§12.2, p. 117)][kolar1993natural]. -/
def targetProj (j : FirstJetBundle IE IM π) : E :=
  Quotient.lift (s := LocalSection.setoid IE IM π j.1) (fun φ => φ.toFun j.1)
    (fun _ _ h => h.1) j.2

@[simp]
theorem sourceProj_jet (φ : LocalSection IE IM π x) : φ.jet.sourceProj = x :=
  rfl

@[simp]
theorem targetProj_jet (φ : LocalSection IE IM π x) : φ.jet.targetProj = φ.toFun x :=
  rfl

/-- **Every point of the first jet bundle is the `1`-jet of a local section.** For every `j` in
`J¹E` there is a local smooth section `φ` of `π` at the source of `j` with `j = j¹ φ`.

Source: derived here. -/
theorem exists_jet_eq (j : FirstJetBundle IE IM π) :
    ∃ φ : LocalSection IE IM π j.sourceProj, φ.jet = j := by
  rcases j with ⟨x, q⟩
  induction q using Quotient.inductionOn with
  | h φ => exact ⟨φ, rfl⟩

/-- **First prolongation of a smooth section.** Let `φ` be a smooth (`C^∞`) section of
`π : E → M` on an open set `U` of `M`: `π (φ y) = y` for every `y ∈ U`. Its first prolongation
`j¹φ : U → J¹E` sends `x ∈ U` to the `1`-jet `j¹ₓ φ`.

Source: [I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*
(§12.2, p. 117, and §12.16, p. 124)][kolar1993natural]. -/
def prolongation (φ : M → E) {U : Set M} (hU : IsOpen U) (hφ : ContMDiffOn IM IE ∞ φ U)
    (hπφ : ∀ y ∈ U, π (φ y) = y) (x : U) : FirstJetBundle IE IM π :=
  (LocalSection.mk φ U hU x.2 hφ hπφ).jet

/-- **The first prolongation is a section of the source projection.** For a smooth section `φ`
of `π` on an open set `U`, the source of `j¹ₓ φ` is `x` for every `x ∈ U`.

Source: [I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*
(§12.16, p. 124)][kolar1993natural]. -/
theorem sourceProj_prolongation (φ : M → E) {U : Set M} (hU : IsOpen U)
    (hφ : ContMDiffOn IM IE ∞ φ U) (hπφ : ∀ y ∈ U, π (φ y) = y) (x : U) :
    (prolongation φ hU hφ hπφ x).sourceProj = x :=
  rfl

/-- **The first prolongation lies over the section.** For a smooth section `φ` of `π` on an
open set `U`, the target of `j¹ₓ φ` is `φ x` for every `x ∈ U`.

Source: [I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*
(§12.2, p. 117)][kolar1993natural]. -/
theorem targetProj_prolongation (φ : M → E) {U : Set M} (hU : IsOpen U)
    (hφ : ContMDiffOn IM IE ∞ φ U) (hπφ : ∀ y ∈ U, π (φ y) = y) (x : U) :
    (prolongation φ hU hφ hπφ x).targetProj = φ x :=
  rfl

end FirstJetBundle

end Manifold
