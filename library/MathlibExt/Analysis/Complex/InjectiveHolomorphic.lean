/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ZInQKernel/Contrib/OneProof/DelignePrintShapedMilne/HolInversion.lean` (Deicyde/diophantine-z-q,
commit fd7e059fbea366791df31586eb78408c286b9470): the lemma that `ℂ` has no isolated points, the
open mapping step for injective maps, the nonvanishing of the derivative, the derivative of the
inverse, the transfer to a one-dimensional complex normed space and the three statements on
one-dimensional complex manifolds, with their proofs.
Copyright 2026 the contributors to Deicyde/diophantine-z-q.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Deicyde
-/

/-
Changes from the source file named above:

* Not adapted: `continuousAt_invFunOn` and `differentiableAt_invFunOn`, which ATLAS's
  `Complex.analyticAt_invFunOn` supersedes (same hypotheses, analytic conclusion), and the
  six-part conclusion of `biholomorphic_onto_image`, which is replaced by ATLAS's
  `MetaMathlibExt.IsBiholomorphicOn`.
* Renamed: `isOpen_image` to `Complex.isOpen_image_of_injOn`, `deriv_ne_zero` to
  `Complex.deriv_ne_zero_of_injOn`, `hasDerivAt_invFunOn` to `Complex.hasDerivAt_invFunOn`,
  `range_mem_nhds_and_mdifferentiableAt` to
  `MDifferentiable.range_mem_nhds_and_mdifferentiableAt_of_leftInverse`, `isOpen_range` to
  `MDifferentiable.isOpen_range_of_injective`, `exists_homeomorph_of_bijective` to
  `MDifferentiable.exists_homeomorph_of_bijective`; made private: `false_of_eventually_eq` (as
  `not_eventually_eq_self`, stated as a negation), `nhds_le_map_nhds` (as
  `nhds_le_map_nhds_of_injOn`) and `exists_inverse` (as `exists_inverse_of_finrank_eq_one`).
* `Complex.deriv_ne_zero_of_injOn` and `Complex.hasDerivAt_invFunOn` take the differentiability
  and continuity of the inverse from `Complex.analyticAt_invFunOn`; `Complex.hasDerivAt_invFunOn`
  no longer assumes `deriv f z ≠ 0`, which `Complex.deriv_ne_zero_of_injOn` now provides.
* Added `Complex.isBiholomorphicOn_image_of_injOn`, which concludes
  `MetaMathlibExt.IsBiholomorphicOn f U (f '' U)`; the transfer to a one-dimensional space now
  starts from it.
* Dropped the namespace `DelignePSMilne.HolInversion`, `set_option autoImplicit false` and
  `noncomputable section`; `show` became `change`; `=>` became `↦`; module-system header with
  narrow imports; docstrings rewritten to state every hypothesis.
-/

module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import MathlibExt.Analysis.Complex.Biholomorphic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import MathlibExt.Analysis.Complex.HarmonicConjugateSimplyConnected

/-!
# Injective holomorphic maps

Let `U ⊆ ℂ` be open and let `f : ℂ → ℂ` be complex differentiable on `U` and injective on `U`.
ATLAS's `Complex.analyticAt_invFunOn` shows that the inverse `invFunOn f U` is analytic at every
point of `f '' U`. From it this file derives:

* `Complex.isOpen_image_of_injOn`: `f '' U` is open;
* `Complex.deriv_ne_zero_of_injOn`: `deriv f z ≠ 0` for every `z ∈ U`;
* `Complex.hasDerivAt_invFunOn`: `invFunOn f U` has derivative `(deriv f z)⁻¹` at `f z`;
* `Complex.isBiholomorphicOn_image_of_injOn`: `f` is a biholomorphic map of `U` onto `f '' U`, in
  the sense of `MetaMathlibExt.IsBiholomorphicOn`.

None of these assumes that `U` is connected.

On complex manifolds modelled on a complex normed space `E` of dimension one, with complex
differentiable (hence holomorphic) transition maps, the same holds in charts:

* `MDifferentiable.range_mem_nhds_and_mdifferentiableAt_of_leftInverse`: if `F : M → N` is
  holomorphic and injective and `G` is a left inverse of `F`, then the range of `F` is a
  neighbourhood of each of its points and `G` is holomorphic there;
* `MDifferentiable.isOpen_range_of_injective`: an injective holomorphic map has open range;
* `MDifferentiable.exists_homeomorph_of_bijective`: a bijective holomorphic map is a
  homeomorphism whose inverse is holomorphic.

These assume no connectedness, compactness, separation or countability of `M` and `N`.

## References

* W. Rudin, *Real and Complex Analysis*, third edition, McGraw-Hill, 1987, Theorem 10.33.
-/

@[expose] public section

open Filter Function Set Topology
open scoped Manifold

/-- `ℂ` has no isolated points: no point `z` has a neighbourhood on which every point equals
`z`. -/
private lemma not_eventually_eq_self (z : ℂ) : ¬∀ᶠ w in 𝓝 z, w = z := by
  intro h
  have h2 : ∀ᶠ w in 𝓝[≠] z, False := by
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with w hw1 hw2
    exact hw2 hw1
  exact h2.exists.elim fun _ h ↦ h

namespace Complex

variable {f : ℂ → ℂ} {U : Set ℂ}

/-- Let `U ⊆ ℂ` be open, let `f : ℂ → ℂ` be complex differentiable on `U` and injective on `U`,
and let `z ∈ U`. Then `f` maps every neighbourhood of `z` onto a neighbourhood of `f z`: by the
open mapping theorem, since injectivity rules out the locally constant case. -/
private theorem nhds_le_map_nhds_of_injOn (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) {z : ℂ} (hz : z ∈ U) : 𝓝 (f z) ≤ map f (𝓝 z) := by
  rcases (hf.analyticAt (hU.mem_nhds hz)).eventually_constant_or_nhds_le_map_nhds with h | h
  · exact (not_eventually_eq_self z ((h.and (hU.mem_nhds hz)).mono
      fun w hw ↦ hinj hw.2 hz hw.1)).elim
  · exact h

/-- **The image of an open set under an injective holomorphic map is open.** Let `U ⊆ ℂ` be open
and let `f : ℂ → ℂ` be complex differentiable on `U` and injective on `U`. Then `f '' U` is open.
`U` need not be connected. -/
theorem isOpen_image_of_injOn (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  exact nhds_le_map_nhds_of_injOn hU hf hinj hz (image_mem_map (hU.mem_nhds hz))

/-- Let `U ⊆ ℂ` be open, let `f : ℂ → ℂ` be complex differentiable on `U` and injective on `U`,
and let `z ∈ U`. Then `f` has derivative `deriv f z` at `invFunOn f U (f z)`, which is `z`, and
`f ∘ invFunOn f U` equals the identity on a neighbourhood of `f z`. -/
private theorem hasDerivAt_and_comp_invFunOn_eventuallyEq_id (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt f (deriv f z) (invFunOn f U (f z)) ∧ f ∘ invFunOn f U =ᶠ[𝓝 (f z)] id := by
  have hfd : HasDerivAt f (deriv f z) (invFunOn f U (f z)) := by
    rw [hinj.leftInvOn_invFunOn hz]
    exact ((hf z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have himage := (isOpen_image_of_injOn hU hf hinj).mem_nhds (mem_image_of_mem f hz)
  exact ⟨hfd, (surjOn_image f U).rightInvOn_invFunOn.eqOn.eventuallyEq_of_mem himage⟩

/-- **An injective holomorphic map has nonvanishing derivative.** Let `U ⊆ ℂ` be open and let
`f : ℂ → ℂ` be complex differentiable on `U` and injective on `U`. Then `deriv f z ≠ 0` for every
`z ∈ U`. `U` need not be connected. -/
theorem deriv_ne_zero_of_injOn (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    {z : ℂ} (hz : z ∈ U) : deriv f z ≠ 0 := by
  intro h0
  obtain ⟨hfd, hid⟩ := hasDerivAt_and_comp_invFunOn_eventuallyEq_id hU hf hinj hz
  rw [h0] at hfd
  exact not_differentiableAt_of_local_left_inverse_hasDerivAt_zero hfd hid
    (Complex.analyticAt_invFunOn hU hf hinj hz).differentiableAt

/-- **The derivative of the inverse of an injective holomorphic map.** Let `U ⊆ ℂ` be open and
let `f : ℂ → ℂ` be complex differentiable on `U` and injective on `U`. Then for every `z ∈ U` the
inverse `invFunOn f U` has derivative `(deriv f z)⁻¹` at `f z`. No hypothesis on `deriv f z` is
needed, as it is nonzero (`Complex.deriv_ne_zero_of_injOn`). `U` need not be connected. -/
theorem hasDerivAt_invFunOn (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    {z : ℂ} (hz : z ∈ U) : HasDerivAt (invFunOn f U) (deriv f z)⁻¹ (f z) := by
  obtain ⟨hfd, hid⟩ := hasDerivAt_and_comp_invFunOn_eventuallyEq_id hU hf hinj hz
  exact HasDerivAt.of_local_left_inverse (Complex.analyticAt_invFunOn hU hf hinj hz).continuousAt
    hfd (deriv_ne_zero_of_injOn hU hf hinj hz) hid

/-- **An injective holomorphic map is biholomorphic onto its image.** Let `U ⊆ ℂ` be open and let
`f : ℂ → ℂ` be complex differentiable on `U` and injective on `U`. Then `f` is a biholomorphic map
of `U` onto `f '' U` in the sense of `MetaMathlibExt.IsBiholomorphicOn`: `f '' U` is open, and some
inverse `g`, for example `invFunOn f U` (the witness used in the proof), is complex differentiable
on `f '' U`, maps `f '' U` bijectively onto `U` and inverts `f` on both sides. `U` need not be
connected. -/
theorem isBiholomorphicOn_image_of_injOn (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) : MetaMathlibExt.IsBiholomorphicOn f U (f '' U) := by
  refine ⟨hU, isOpen_image_of_injOn hU hf hinj, hf, hinj, rfl, invFunOn f U, ?_,
    InvOn.bijOn ⟨fun w hw ↦ invFunOn_eq hw, hinj.leftInvOn_invFunOn⟩
      (fun w hw ↦ invFunOn_mem hw) (mapsTo_image f U),
    fun z hz ↦ hinj.leftInvOn_invFunOn hz, fun w hw ↦ invFunOn_eq hw⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (Complex.analyticAt_invFunOn hU hf hinj hz).differentiableAt.differentiableWithinAt

end Complex

section OneDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Let `E` be a complex normed space of dimension one (`hE`), let `U ⊆ E` be open and let
`g : E → E` be complex differentiable on `U` and injective on `U`. Then `g '' U` is open, and some
`k : E → E` maps `g '' U` to `U`, inverts `g` on both sides and is complex differentiable on
`g '' U`. This is `Complex.isBiholomorphicOn_image_of_injOn` transported along a continuous linear
equivalence `E ≃L[ℂ] ℂ`. -/
private theorem exists_inverse_of_finrank_eq_one (hE : Module.finrank ℂ E = 1) {g : E → E}
    {U : Set E} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) (hinj : InjOn g U) :
    IsOpen (g '' U) ∧ ∃ k : E → E, MapsTo k (g '' U) U ∧ LeftInvOn k g U ∧
      RightInvOn k g (g '' U) ∧ DifferentiableOn ℂ k (g '' U) := by
  let e : E ≃L[ℂ] ℂ :=
    (LinearEquiv.ofFinrankEq E ℂ (by rw [hE, Module.finrank_self])).toContinuousLinearEquiv
  have hU₁ : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  have hg₁ : DifferentiableOn ℂ (e ∘ g ∘ e.symm) (e.symm ⁻¹' U) :=
    e.differentiable.comp_differentiableOn (hg.comp e.symm.differentiableOn fun _ hx ↦ hx)
  have hinj₁ : InjOn (e ∘ g ∘ e.symm) (e.symm ⁻¹' U) := by
    intro a ha b hb hab
    exact e.symm.injective (hinj ha hb (e.injective hab))
  obtain ⟨-, ho, -, -, -, k₁, hdiff, hbij, hleft, hright⟩ :=
    Complex.isBiholomorphicOn_image_of_injOn hU₁ hg₁ hinj₁
  have himg : g '' U = e ⁻¹' ((e ∘ g ∘ e.symm) '' (e.symm ⁻¹' U)) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e z, by simpa using hz, by simp⟩
    · rintro ⟨w, hw, hwy⟩
      refine ⟨e.symm w, hw, e.injective ?_⟩
      simpa using hwy
  refine ⟨by rw [himg]; exact ho.preimage e.continuous, e.symm ∘ k₁ ∘ e,
    fun y hy ↦ hbij.mapsTo (by rwa [himg] at hy), fun z hz ↦ ?_, fun y hy ↦ ?_, ?_⟩
  · have h := hleft (e z) (show e z ∈ e.symm ⁻¹' U by simpa using hz)
    simp only [comp_apply, ContinuousLinearEquiv.symm_apply_apply] at h ⊢
    rw [h, ContinuousLinearEquiv.symm_apply_apply]
  · exact e.injective (hright _ (by rwa [himg] at hy))
  · rw [himg]
    exact e.symm.differentiable.comp_differentiableOn
      (hdiff.comp e.differentiableOn fun _ hx ↦ hx)

end OneDimensional

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) 1 N]

namespace MDifferentiable

/-- **A left inverse of an injective holomorphic map is holomorphic on its range.** Let `E` be a
finite-dimensional complex normed space of dimension one (`hE`), and let `M` and `N` be charted
spaces modelled on `E` whose transition maps are complex differentiable, hence holomorphic
(`IsManifold 𝓘(ℂ, E) 1`). Let `F : M → N` be holomorphic (`hF`) and injective (`hinj`), and let
`G : N → M` satisfy `G (F x) = x` for every `x` (`hG`). Then for every `x₀ : M` the range of `F`
is a neighbourhood of `F x₀`, and `G` is holomorphic at `F x₀`. No connectedness, compactness,
separation or countability of `M` or `N` is assumed. -/
theorem range_mem_nhds_and_mdifferentiableAt_of_leftInverse (hE : Module.finrank ℂ E = 1)
    {F : M → N} {G : N → M} (hF : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) F) (hinj : Injective F)
    (hG : ∀ x, G (F x) = x) (x₀ : M) :
    range F ∈ 𝓝 (F x₀) ∧ MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) G (F x₀) := by
  -- Dimension one makes `E` finite-dimensional.
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  have hUo : IsOpen ((chartAt E x₀).target ∩
      (chartAt E x₀).symm ⁻¹' (F ⁻¹' (chartAt E (F x₀)).source)) :=
    (chartAt E x₀).continuousOn_symm.isOpen_inter_preimage (chartAt E x₀).open_target
      ((chartAt E (F x₀)).open_source.preimage hF.continuous)
  have hx₀ : chartAt E x₀ x₀ ∈ (chartAt E x₀).target ∩
      (chartAt E x₀).symm ⁻¹' (F ⁻¹' (chartAt E (F x₀)).source) := by
    refine ⟨(chartAt E x₀).map_source (mem_chart_source E x₀), ?_⟩
    change F ((chartAt E x₀).symm (chartAt E x₀ x₀)) ∈ (chartAt E (F x₀)).source
    rw [(chartAt E x₀).left_inv (mem_chart_source E x₀)]
    exact mem_chart_source E (F x₀)
  have hfd : DifferentiableOn ℂ (chartAt E (F x₀) ∘ F ∘ (chartAt E x₀).symm)
      ((chartAt E x₀).target ∩ (chartAt E x₀).symm ⁻¹' (F ⁻¹' (chartAt E (F x₀)).source)) := by
    intro z hz
    have h := ((mdifferentiableAt_iff_of_mem_source (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, E))
      ((chartAt E x₀).map_target hz.1) hz.2).1 (hF ((chartAt E x₀).symm z))).2
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, range_id, id_comp, comp_id,
      differentiableWithinAt_univ] at h
    rw [(chartAt E x₀).right_inv hz.1] at h
    exact h.differentiableWithinAt
  have hinjU : InjOn (chartAt E (F x₀) ∘ F ∘ (chartAt E x₀).symm)
      ((chartAt E x₀).target ∩ (chartAt E x₀).symm ⁻¹' (F ⁻¹' (chartAt E (F x₀)).source)) := by
    intro a ha b hb hab
    exact (chartAt E x₀).symm.injOn ha.1 hb.1
      (hinj ((chartAt E (F x₀)).injOn ha.2 hb.2 hab))
  obtain ⟨himo, k, hmaps, hleft, hright, hkd⟩ := exists_inverse_of_finrank_eq_one hE hUo hfd hinjU
  -- on `V`, `F` is onto and `G = φ⁻¹ ∘ k ∘ ψ`
  have hVo : IsOpen ((chartAt E (F x₀)).source ∩ (chartAt E (F x₀)) ⁻¹'
      ((chartAt E (F x₀) ∘ F ∘ (chartAt E x₀).symm) '' ((chartAt E x₀).target ∩
        (chartAt E x₀).symm ⁻¹' (F ⁻¹' (chartAt E (F x₀)).source)))) :=
    (chartAt E (F x₀)).continuousOn.isOpen_inter_preimage (chartAt E (F x₀)).open_source himo
  have hψx₀ : chartAt E (F x₀) (F x₀) ∈ (chartAt E (F x₀) ∘ F ∘ (chartAt E x₀).symm) ''
      ((chartAt E x₀).target ∩ (chartAt E x₀).symm ⁻¹' (F ⁻¹' (chartAt E (F x₀)).source)) := by
    refine ⟨chartAt E x₀ x₀, hx₀, ?_⟩
    simp only [comp_apply, (chartAt E x₀).left_inv (mem_chart_source E x₀)]
  have hFx₀V : F x₀ ∈ (chartAt E (F x₀)).source ∩ (chartAt E (F x₀)) ⁻¹'
      ((chartAt E (F x₀) ∘ F ∘ (chartAt E x₀).symm) '' ((chartAt E x₀).target ∩
        (chartAt E x₀).symm ⁻¹' (F ⁻¹' (chartAt E (F x₀)).source))) :=
    ⟨mem_chart_source E (F x₀), hψx₀⟩
  have hkey : ∀ y ∈ (chartAt E (F x₀)).source ∩ (chartAt E (F x₀)) ⁻¹'
      ((chartAt E (F x₀) ∘ F ∘ (chartAt E x₀).symm) '' ((chartAt E x₀).target ∩
        (chartAt E x₀).symm ⁻¹' (F ⁻¹' (chartAt E (F x₀)).source))),
      F ((chartAt E x₀).symm (k (chartAt E (F x₀) y))) = y ∧
        G y = (chartAt E x₀).symm (k (chartAt E (F x₀) y)) := by
    intro y hy
    have h1 : F ((chartAt E x₀).symm (k (chartAt E (F x₀) y))) = y :=
      (chartAt E (F x₀)).injOn (hmaps hy.2).2 hy.1 (hright hy.2)
    refine ⟨h1, ?_⟩
    conv_lhs => rw [← h1]
    exact hG _
  refine ⟨mem_of_superset (hVo.mem_nhds hFx₀V) fun y hy ↦ ⟨_, (hkey y hy).1⟩, ?_⟩
  -- holomorphy of `G` at `F x₀`, in the charts at `F x₀` and `x₀`
  have hk₀ : DifferentiableAt ℂ k (chartAt E (F x₀) (F x₀)) :=
    hkd.differentiableAt (himo.mem_nhds hψx₀)
  have hcont : ContinuousAt G (F x₀) := by
    have hc1 : ContinuousAt (k ∘ chartAt E (F x₀)) (F x₀) :=
      hk₀.continuousAt.comp ((chartAt E (F x₀)).continuousAt (mem_chart_source E (F x₀)))
    have hc : ContinuousAt ((chartAt E x₀).symm ∘ k ∘ chartAt E (F x₀)) (F x₀) :=
      ContinuousAt.comp (f := k ∘ chartAt E (F x₀))
        ((chartAt E x₀).continuousAt_symm (hmaps hψx₀).1) hc1
    refine hc.congr ?_
    filter_upwards [hVo.mem_nhds hFx₀V] with y hy
    exact ((hkey y hy).2).symm
  have hGx₀ : G (F x₀) ∈ (chartAt E x₀).source := by
    rw [hG]
    exact mem_chart_source E x₀
  refine (mdifferentiableAt_iff_of_mem_source (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, E))
    (mem_chart_source E (F x₀)) hGx₀).2 ⟨hcont, ?_⟩
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, range_id, id_comp, comp_id, differentiableWithinAt_univ]
  refine hk₀.congr_of_eventuallyEq ?_
  have hWo : IsOpen ((chartAt E (F x₀)).target ∩
      ((chartAt E (F x₀) ∘ F ∘ (chartAt E x₀).symm) '' ((chartAt E x₀).target ∩
        (chartAt E x₀).symm ⁻¹' (F ⁻¹' (chartAt E (F x₀)).source)))) :=
    (chartAt E (F x₀)).open_target.inter himo
  filter_upwards [hWo.mem_nhds ⟨(chartAt E (F x₀)).map_source (mem_chart_source E (F x₀)),
    hψx₀⟩] with w hw
  have hwV : (chartAt E (F x₀)).symm w ∈ (chartAt E (F x₀)).source ∩ (chartAt E (F x₀)) ⁻¹'
      ((chartAt E (F x₀) ∘ F ∘ (chartAt E x₀).symm) '' ((chartAt E x₀).target ∩
        (chartAt E x₀).symm ⁻¹' (F ⁻¹' (chartAt E (F x₀)).source))) := by
    refine ⟨(chartAt E (F x₀)).map_target hw.1, ?_⟩
    rw [mem_preimage, (chartAt E (F x₀)).right_inv hw.1]
    exact hw.2
  simp only [comp_apply]
  rw [(hkey _ hwV).2, (chartAt E (F x₀)).right_inv hw.1,
    (chartAt E x₀).right_inv (hmaps hw.2).1]

/-- **The range of an injective holomorphic map is open.** Let `E` be a finite-dimensional
complex normed space of dimension one (`hE`), and let `M` and `N` be charted spaces modelled on
`E` whose transition maps are complex differentiable, hence holomorphic
(`IsManifold 𝓘(ℂ, E) 1`). If `F : M → N` is holomorphic (`hF`) and injective (`hinj`), then the
range of `F` is open in `N`. No connectedness, compactness, separation or countability of `M` or
`N` is assumed. -/
theorem isOpen_range_of_injective (hE : Module.finrank ℂ E = 1) {F : M → N}
    (hF : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) F) (hinj : Injective F) : IsOpen (range F) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, rfl⟩
  have : Nonempty M := ⟨x⟩
  exact (range_mem_nhds_and_mdifferentiableAt_of_leftInverse hE hF hinj
    (leftInverse_invFun hinj) x).1

/-- **A bijective holomorphic map of one-dimensional complex manifolds is biholomorphic.** Let `E`
be a finite-dimensional complex normed space of dimension one (`hE`), and let `M` and `N` be
charted spaces modelled on `E` whose transition maps are complex differentiable, hence holomorphic
(`IsManifold 𝓘(ℂ, E) 1`). If `F : M → N` is holomorphic (`hF`) and bijective (`hbij`), then `F`
is the underlying map of a homeomorphism `e : M ≃ₜ N` whose inverse is holomorphic. No
connectedness, compactness, separation or countability of `M` or `N` is assumed. -/
theorem exists_homeomorph_of_bijective (hE : Module.finrank ℂ E = 1) {F : M → N}
    (hF : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) F) (hbij : Bijective F) :
    ∃ e : M ≃ₜ N, ⇑e = F ∧ MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm := by
  have hG : ∀ x, surjInv hbij.2 (F x) = x := leftInverse_surjInv hbij
  have hGd : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (surjInv hbij.2) := fun y ↦ by
    obtain ⟨x, rfl⟩ := hbij.2 y
    exact (range_mem_nhds_and_mdifferentiableAt_of_leftInverse hE hF hbij.1 hG x).2
  exact ⟨Homeomorph.mk (Equiv.ofBijective F hbij) hF.continuous hGd.continuous, rfl, hGd⟩

end MDifferentiable

end Manifold
