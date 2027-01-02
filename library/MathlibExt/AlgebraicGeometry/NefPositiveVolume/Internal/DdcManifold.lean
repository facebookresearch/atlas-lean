/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.WedgeStokes
public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.TopForms

/-!
# The operator `d dᶜ` on smooth functions on a complex manifold

The global forms `dcForm v` and `ddcForm v` attached to a smooth real function `v` on a complex
manifold. In every chart they are given by the Euclidean formulas (`chart_dcForm`, `pull_ddcAt`),
and `ddcForm v` is closed of type (1,1).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open Complex Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]

-- Real functions on a manifold modelled on `ℂⁿ` which are smooth on the underlying real manifold.
abbrev Smooth (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M] (v : M → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, En n) 𝓘(ℝ, ℝ) ∞ v

-- A real function `v` on the manifold read in the chart at `a`: the composition of `v` with the
-- inverse of the chart.
def inChart (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M] (v : M → ℝ) (a : M) :
    En n → ℝ := fun z ↦ v ((realChart n a).symm z)

theorem Smooth.inChart_contDiffOn [IsManifold 𝓘(ℝ, En n) ∞ M] {v : M → ℝ} (hv : Smooth n v)
    (a : M) : ContDiffOn ℝ ∞ (inChart n v a) (realChart n a).target :=
  (hv.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, En n)) (n := ∞) a)).contDiffOn

theorem Smooth.inChart_contDiffAt [IsManifold 𝓘(ℝ, En n) ∞ M] {v : M → ℝ} (hv : Smooth n v) {a : M}
    {z : En n} (hz : z ∈ (realChart n a).target) : ContDiffAt ℝ ∞ (inChart n v a) z :=
  (hv.inChart_contDiffOn a).contDiffAt (extChartAt_target_mem_nhds' hz)

theorem inChart_eventuallyEq_comp (v : M → ℝ) {a b : M} {z : En n}
    (hz : z ∈ (realChart n a).target) (hb : (realChart n a).symm z ∈ (realChart n b).source) :
    inChart n v a =ᶠ[𝓝 z] inChart n v b ∘ fun y ↦ realChart n b ((realChart n a).symm y) := by
  have h1 : ContinuousAt (realChart n a).symm z := continuousAt_extChartAt_symm'' hz
  filter_upwards [h1.preimage_mem_nhds ((isOpen_extChartAt_source b).mem_nhds hb)] with y hy
  simp only [inChart, Function.comp]
  rw [(realChart n b).left_inv hy]

private theorem dcEuclid_comp {h : En n → ℝ} {F : En n → En n} {z : En n}
    (hF : DifferentiableAt ℂ F z) (hh : DifferentiableAt ℝ h (F z)) :
    dcEuclid (h ∘ F) z = (dcEuclid h (F z)).compContinuousLinearMap
      ((fderiv ℂ F z).restrictScalars ℝ) := by
  ext v
  rw [dcEuclid_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply, dcEuclid_apply,
    fderiv_comp z hh (hF.restrictScalars ℝ), hF.fderiv_restrictScalars ℝ]
  simp

private theorem dcEuclid_congr {g h : En n → ℝ} {z : En n} (he : g =ᶠ[𝓝 z] h) :
    dcEuclid g z = dcEuclid h z := by
  rw [dcEuclid, dcEuclid, he.fderiv_eq]

variable [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M]

-- The one-form `dᶜ v` of a real function `v` on the manifold, before its smoothness is known: its
-- value at `x` is `dᶜ` of `v` read in the chart at `x`, taken at the coordinate of `x`.
def dcRough (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M] (v : M → ℝ) :
    RoughForm ℝ (En n) M ⊤ 1 := fun x ↦ dcEuclid (inChart n v x.1) (realChart n x.1 x.1)

-- The smooth global one-form `dᶜ v` of a smooth function `v`.
def dcForm (v : M → ℝ) (hv : Smooth n v) : Forms n M 1 :=
  ⟨dcRough n v, by
    intro a
    rw [realChart_domain]
    have h1 : ∀ z ∈ (realChart n a).target,
        chartForm ℝ (En n) M (dcRough n v) a z = dcEuclid (inChart n v a) z := by
      intro z hz
      rw [chartForm_eq _ hz]
      have hb := mem_extChartAt_source (I := 𝓘(ℝ, En n)) ((realChart n a).symm z)
      have h2 := transition_contDiffAt (n := n) hz hb
      rw [dcEuclid_congr (inChart_eventuallyEq_comp v hz hb),
        dcEuclid_comp (h2.differentiableAt (by simp))
        ((hv.inChart_contDiffAt ((realChart n _).map_source hb)).differentiableAt (by simp))]
      rfl
    have h3 : ContDiffOn ℝ ∞ (dcEuclid (inChart n v a)) (realChart n a).target := by
      rw [dcEuclid_eq]
      exact (dcHessian n).contDiff.comp_contDiffOn
        ((hv.inChart_contDiffOn a).fderiv_of_isOpen (isOpen_extChartAt_target a) (by simp))
    exact h3.congr h1⟩

theorem chart_dcForm {v : M → ℝ} (hv : Smooth n v) {a : M} {z : En n}
    (hz : z ∈ (realChart n a).target) :
    chartForm ℝ (En n) M (dcForm v hv).val a z = dcEuclid (inChart n v a) z := by
  rw [chartForm_eq _ hz]
  have hb := mem_extChartAt_source (I := 𝓘(ℝ, En n)) ((realChart n a).symm z)
  have h2 := transition_contDiffAt (n := n) hz hb
  rw [dcEuclid_congr (inChart_eventuallyEq_comp v hz hb),
    dcEuclid_comp (h2.differentiableAt (by simp))
    ((hv.inChart_contDiffAt ((realChart n _).map_source hb)).differentiableAt (by simp))]
  rfl

-- The two-form `d dᶜ v` at a point `x`: `d dᶜ` of `v` read in the chart at `x`, taken at the
-- coordinate of `x`.
def ddcAt (v : M → ℝ) (x : M) : TwoForm n := ddcEuclid (inChart n v x) (realChart n x x)

theorem pull_ddcAt {v : M → ℝ} (hv : Smooth n v) {a : M} {z : En n}
    (hz : z ∈ (realChart n a).target) :
    pull (chartTransition a z) (ddcAt (n := n) v ((realChart n a).symm z)) =
      ddcEuclid (inChart n v a) z := by
  have hb := mem_extChartAt_source (I := 𝓘(ℝ, En n)) ((realChart n a).symm z)
  have h2 := transition_contDiffAt (n := n) hz hb
  rw [ddcEuclid_congr (inChart_eventuallyEq_comp v hz hb),
    ddcEuclid_comp h2 (hv.inChart_contDiffAt ((realChart n _).map_source hb))]
  rfl

omit [IsManifold 𝓘(ℂ, En n) ∞ M] in
theorem ddcAt_oneOne {v : M → ℝ} (hv : Smooth n v) (x : M) : OneOne (ddcAt (n := n) v x) :=
  ddcEuclid_oneOne ((hv.inChart_contDiffAt (mem_extChartAt_target x)).of_le (by simp))

variable [ExteriorTheory ℝ (En n) M]

-- The global two-form `d dᶜ v` of a smooth function `v`: the exterior derivative of `dcForm v hv`.
def ddcForm (v : M → ℝ) (hv : Smooth n v) : Forms n M 2 := d ℝ (En n) M 1 (dcForm v hv)

theorem formAt_ddcForm {v : M → ℝ} (hv : Smooth n v) (x : M) :
    formAt (ddcForm v hv).val x = ddcAt (n := n) v x := by
  rw [ddcForm, formAt_d, ddcAt, ddcEuclid]
  apply Filter.EventuallyEq.extDeriv_eq
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, En n)) x] with y hy using chart_dcForm hv hy

theorem d_ddcForm {v : M → ℝ} (hv : Smooth n v) : d ℝ (En n) M 2 (ddcForm v hv) = 0 :=
  Subtype.ext (ExteriorTheory.square_zero 1 (dcForm v hv))

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
