/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
public import MathlibExt.AlgebraicGeometry.HorizontalRadialVariation
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import MathlibExt.AlgebraicGeometry.FlatBundleMonodromyNativeFlatHorizontalLocallyConstant

/-!
# Curvature in a fixed chart

On a smooth real manifold modeled on complex coordinate space, a flat smooth
connection has zero curvature in a fixed chart over the chosen frame domain.
The symmetry of the second derivative cancels the extra terms in the change
of coordinates. In this frame, every initial vector gives a local horizontal
solution. Local uniqueness holds for any smooth connection.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalCharts

open KahlerClassGeometry SmoothHarmonicBundleGeometry ManifoldDifferentialForms
open Set Filter Topology
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise

variable {n r : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  {B : SmoothComplexBundle n M r} (A : SmoothConnection B) (i : Fin B.count)

local notation "X" => Coordinates n
local notation "𝕀" => 𝓘(ℝ, X)
local notation "χ" => extChartAt 𝕀
local notation "Ω" => chartDomain ℝ X M (frameOpen B i)
local notation "P" => chartConnectionMatrix B A.matrix i

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]

/-- On a smooth real manifold with complex coordinate model, the chart
connection applied to the chart derivative recovers the original connection
at every point in the intersection of the frame and chart domains. -/
theorem chart_apply (x : M) {y : M} (hy : y ∈ (χ x).source)
    (hi : y ∈ B.core.baseSet i) (u : X) :
    P x (χ x y) (mfderiv 𝕀 𝕀 (χ x) y u) = A.matrix i y u := by
  have he := (χ x).left_inv hy
  have hz : χ x y ∈ Ω x := ⟨(χ x).map_source hy, show (χ x).symm (χ x y) ∈ B.core.baseSet i
    from he.symm ▸ hi⟩
  have hd := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hy
  simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hd
  rw [chartConnectionMatrix, dite_eq_left hz, ContinuousLinearMap.comp_apply]
  change A.matrix i ((χ x).symm (χ x y)) ((_ ∘L _) u) = _
  rw [hd, he]
  rfl

private theorem coord_change (x y : M) {z : X} (hz : z ∈ Ω x)
    (hy : (χ x).symm z ∈ (χ y).source) :
    P x z = (P y (χ y ((χ x).symm z))).comp
      (fderiv ℝ ((χ y) ∘ (χ x).symm) z) := by
  have hx := (contMDiffOn_extChartAt_symm (I := 𝕀) (n := ∞) x).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds hz.1)
  have hd := mfderiv_comp z (mdifferentiableAt_extChartAt (I := 𝕀)
    (x := y) (by simpa only [extChartAt_source] using hy)) (hx.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  ext v : 1
  rw [ContinuousLinearMap.comp_apply]
  have he : fderiv ℝ ((χ y) ∘ (χ x).symm) z v =
      mfderiv 𝕀 𝕀 (χ y) ((χ x).symm z) (mfderiv 𝕀 𝕀 (χ x).symm z v) := DFunLike.congr_fun hd v
  rw [he, chart_apply A i y hy hz.2]
  rw [chartConnectionMatrix, dite_eq_left hz]
  rfl

omit [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] in
private theorem chart_value_deriv (x : M) {z : X} (hz : z ∈ Ω x) (v w : X) :
    fderivWithin ℝ (fun p => chartOneFormValue B A.value i x p w) (Ω x) z v =
      fderiv ℝ (P x) z v w := by
  have he : (fun p => chartOneFormValue B A.value i x p w) =ᶠ[𝓝 z] fun p => P x p w := by
    filter_upwards [(isOpen_frameChartDomain B i x).mem_nhds hz] with p hp
    rw [chartOneFormValue, chartConnectionMatrix, dite_eq_left hp, dite_eq_left hp]
    rfl
  have hd := (differentiableAt_chartConnectionMatrix B A i x hz).hasFDerivAt.clm_apply
    (hasFDerivAt_const w z)
  rw [fderivWithin_of_isOpen (isOpen_frameChartDomain B i x) hz, he.fderiv_eq, hd.fderiv]
  simp

private theorem centered_flat (hA : IsFlat B A) (x : M) (hx : x ∈ B.core.baseSet i)
    (v w : X) :
    fderiv ℝ (P x) (χ x x) v w - fderiv ℝ (P x) (χ x x) w v +
      P x (χ x x) v * P x (χ x x) w - P x (χ x x) w * P x (χ x x) v = 0 := by
  have hz : χ x x ∈ Ω x := ⟨mem_extChartAt_target x, by
    change (χ x).symm (χ x x) ∈ B.core.baseSet i
    rwa [extChartAt_to_inv]⟩
  have h := hA i x hx v w
  have he (u : X) := chart_apply A i x (mem_extChartAt_source x) hx u
  simp only [curvatureValue, exteriorOneForm, chart_value_deriv A i x hz,
    mfderiv_extChartAt_self] at h
  simp only [mfderiv_extChartAt_self] at he
  change ∀ u, P x (χ x x) u = A.matrix i x u at he
  rw [he, he]
  exact h

/-- A flat smooth connection on a real smooth manifold with complex coordinate
model has zero matrix curvature throughout the part of a fixed chart over a
frame, with ordinary real Fréchet derivatives. -/
theorem chart_flat (hA : IsFlat B A) (x : M) {z : X} (hz : z ∈ Ω x) (v w : X) :
    fderiv ℝ (P x) z v w - fderiv ℝ (P x) z w v +
      P x z v * P x z w - P x z w * P x z v = 0 := by
  let y := (χ x).symm z
  let g := (χ y) ∘ (χ x).symm
  have hx := (contMDiffOn_extChartAt_symm (I := 𝕀) (n := ∞) x).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds hz.1)
  have hg : ContDiffAt ℝ ∞ g z :=
    ((contMDiffAt_extChartAt (I := 𝕀) (x := y) (n := ∞)).comp z hx).contDiffAt
  have hy : g z ∈ Ω y := ⟨mem_extChartAt_target y, by
    change (χ y).symm (χ y y) ∈ B.core.baseSet i
    rw [extChartAt_to_inv]
    exact hz.2⟩
  have he : P x =ᶠ[𝓝 z] fun p => (P y (g p)).comp (fderiv ℝ g p) := by
    have hs : (χ y).source ∈ 𝓝 y := by
      rw [extChartAt_source]
      exact (chartAt X y).open_source.mem_nhds (mem_chart_source X y)
    filter_upwards [(isOpen_frameChartDomain B i x).mem_nhds hz, hx.continuousAt hs]
      with p hp hp' using coord_change A i x y hp hp'
  have hd := (((differentiableAt_chartConnectionMatrix B A i y hy).hasFDerivAt.comp
    (f := g) z (hg.differentiableAt (by simp)).hasFDerivAt).clm_comp
      ((hg.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt)
  have hd' (a b : X) : fderiv ℝ (P x) z a b =
      P y (g z) (fderiv ℝ (fderiv ℝ g) z a b) +
      fderiv ℝ (P y) (g z) (fderiv ℝ g z a) (fderiv ℝ g z b) := by
    rw [(hd.congr_of_eventuallyEq he).fderiv]
    rfl
  rw [hd', hd', (hg.isSymmSndFDerivAt (by simp)).eq v w, add_sub_add_left_eq_sub,
    he.eq_of_nhds]
  exact centered_flat A i hA y hz.2 _ _

open HorizontalRadial Metric

local notation "F" => FiberCoordinates r
local notation "𝔽" => 𝓘(ℝ, F)

/-- Smoothness and the horizontal equation at a point in a specified frame,
using the unrestricted manifold derivative and the native connection matrix.
Membership in the frame is imposed separately. -/
def HorizontalAt (f : M → F) (y : M) : Prop :=
  ContMDiffAt 𝕀 𝔽 ∞ f y ∧ ∀ u : X, (show F from mfderiv 𝕀 𝔽 f y u) +
    A.matrix i y u *ᵥ f y = 0

private def centered (x : M) (v : X) : X →L[ℝ] F →L[ℝ] F :=
  (matrixMulVec r).comp (P x (v + χ x x))

omit [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] in
private theorem centered_smooth (x : M) {v : X} (hv : v + χ x x ∈ Ω x) :
    ContDiffAt ℝ ∞ (centered A i x) v := by
  exact contDiffAt_const.clm_comp (((A.smooth i x).contDiffAt
    ((isOpen_frameChartDomain B i x).mem_nhds hv)).comp v
      (f := fun z => z + χ x x) (contDiffAt_id.add contDiffAt_const))

private theorem centered_curvature (hA : IsFlat B A) (x : M) {z : X}
    (hz : z + χ x x ∈ Ω x) (v w : X) (e : F) :
    fderiv ℝ (centered A i x) z v w e - fderiv ℝ (centered A i x) z w v e +
      centered A i x z v (centered A i x z w e) -
        centered A i x z w (centered A i x z v e) = 0 := by
  let L : (X →L[ℝ] Matrices r) →L[ℝ] X →L[ℝ] F →L[ℝ] F :=
    (ContinuousLinearMap.compL ℝ X _ _) (matrixMulVec r)
  have hd := (ContinuousLinearMap.hasFDerivAt («F» := X →L[ℝ] F →L[ℝ] F) L).comp
     (f := fun y => P x (y + χ x x)) z
    ((differentiableAt_chartConnectionMatrix B A i x hz).hasFDerivAt.comp
      (f := fun y => y + χ x x) z ((hasFDerivAt_id (𝕜 := ℝ) z).add_const (χ x x)))
  have he : fderiv ℝ (centered A i x) z = _ := hd.fderiv
  rw [he]
  have h := congrArg (fun m : Matrices r => m *ᵥ e) (chart_flat A i hA x hz v w)
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.zero_mulVec] at h
  exact h

omit [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] in
private theorem near_center (x : M) (hx : x ∈ B.core.baseSet i) :
    ∃ δ > 0, ∀ z ∈ ball (0 : X) δ, z + χ x x ∈ Ω x := by
  have h : ContinuousAt (fun v : X => v + χ x x) 0 := by fun_prop
  have hz : (0 : X) + χ x x ∈ Ω x := by
    rw [zero_add]
    refine ⟨mem_extChartAt_target x, ?_⟩
    change (χ x).symm (χ x x) ∈ B.core.baseSet i
    rwa [extChartAt_to_inv]
  exact Metric.mem_nhds_iff.mp (h ((isOpen_frameChartDomain B i x).mem_nhds hz))

/-- On a smooth real manifold with complex coordinate model, a flat connection
admits a smooth horizontal coordinate function near any point of a frame, with
any prescribed initial coordinates in that frame. -/
theorem frame_exists (hA : IsFlat B A) (x : M) (hx : x ∈ B.core.baseSet i) (e : F) :
    ∃ f : M → F, f x = e ∧ ∀ᶠ y in 𝓝 x, HorizontalAt A i f y := by
  obtain ⟨δ, hδ, h⟩ := near_center i x hx
  obtain ⟨f, hf, hd⟩ := exists_horizontal (A := centered A i x)
    (fun z hz => centered_smooth A i x (h z hz))
    (fun z hz => centered_curvature A i hA x (h z hz)) hδ e
  let g (z : X) := f (z - χ x x)
  refine ⟨g ∘ (χ x), by simp [g, hf], ?_⟩
  have ht : Tendsto (fun y => χ x y - χ x x) (𝓝 x) (𝓝 0) := by
    simpa using (contMDiffAt_extChartAt (I := 𝕀) (n := ∞) (x := x)).continuousAt.tendsto.sub
      (tendsto_const_nhds (x := χ x x))
  filter_upwards [ht.eventually hd, (chartAt X x).open_source.mem_nhds (mem_chart_source X x),
    (B.core.isOpen_baseSet i).mem_nhds hx] with y hy hc hi
  have hc' : ContMDiffAt 𝕀 𝕀 ∞ (χ x) y := contMDiffAt_extChartAt' hc
  have hg : ContDiffAt ℝ ∞ g (χ x y) := hy.1.comp (f := fun z => z - χ x x)
    _ (contDiffAt_id.sub contDiffAt_const)
  refine ⟨hg.contMDiffAt.comp y hc', fun u => ?_⟩
  have hdg := (hy.1.differentiableAt (by simp)).hasFDerivAt.comp (f := fun z => z - χ x x)
    (χ x y) ((hasFDerivAt_id (𝕜 := ℝ) (χ x y)).sub_const (χ x x))
  have hm := mfderiv_comp y (hg.contMDiffAt.mdifferentiableAt (by simp))
    (hc'.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hm
  have hd' : fderiv ℝ g (χ x y) = _ := hdg.fderiv
  rw [hm, hd']
  have he := hy.2 (mfderiv 𝕀 𝕀 (χ x) y u)
  change fderiv ℝ f (χ x y - χ x x) _ =
    -(P x (χ x y - χ x x + χ x x) (mfderiv 𝕀 𝕀 (χ x) y u) *ᵥ f (χ x y - χ x x)) at he
  rw [sub_add_cancel, chart_apply A i x (by simpa using hc) hi] at he
  exact add_eq_zero_iff_eq_neg.mpr he

private theorem frame_pullback {x : M} {f : M → F}
    (hf : ∀ᶠ y in 𝓝 x, HorizontalAt A i f y) (hx : x ∈ B.core.baseSet i) :
    ∀ᶠ v in 𝓝 (0 : X),
      DifferentiableAt ℝ (fun z => f ((χ x).symm (z + χ x x))) v ∧
      ∀ w : X, fderiv ℝ (fun z => f ((χ x).symm (z + χ x x))) v w =
        -centered A i x v w (f ((χ x).symm (v + χ x x))) := by
  obtain ⟨δ, hδ, h⟩ := near_center i x hx
  have hc := (contMDiffOn_extChartAt_symm (I := 𝕀) (n := ∞) x).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  have ht : Tendsto (fun v => (χ x).symm (v + χ x x)) (𝓝 0) (𝓝 x) := by
    have ht' : Tendsto (fun v => v + χ x x) (𝓝 0) (𝓝 (χ x x)) := by
      simpa using (continuousAt_id (x := (0 : X))).tendsto.add (tendsto_const_nhds (x := χ x x))
    simpa only [extChartAt_to_inv, Function.comp_def] using hc.continuousAt.tendsto.comp ht'
  filter_upwards [ball_mem_nhds (0 : X) hδ, ht.eventually hf] with v hv hy
  let z := v + χ x x
  have he := (contMDiffOn_extChartAt_symm (I := 𝕀) (n := ∞) x).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds (h v hv).1)
  have hd := ((hy.1.comp z he).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp
    (f := fun w => w + χ x x) v ((hasFDerivAt_id (𝕜 := ℝ) v).add_const (χ x x))
  refine ⟨hd.differentiableAt, fun w => ?_⟩
  have hm := mfderiv_comp z (hy.1.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hm
  have hf' : fderiv ℝ (fun z => f ((χ x).symm (z + χ x x))) v = _ := hd.fderiv
  rw [hf']
  have he' : fderiv ℝ (f ∘ (χ x).symm) z w =
      mfderiv 𝕀 𝔽 f ((χ x).symm z) (mfderiv 𝕀 𝕀 (χ x).symm z w) := DFunLike.congr_fun hm w
  change fderiv ℝ (f ∘ (χ x).symm) z w = -(P x (v + χ x x) w *ᵥ f ((χ x).symm z))
  rw [he', chartConnectionMatrix, dite_eq_left (h v hv)]
  exact add_eq_zero_iff_eq_neg.mp (hy.2 _)

/-- On a smooth real manifold with complex coordinate model, two coordinate
functions horizontal near a point of a frame and equal there agree locally.
Flatness is unnecessary. -/
theorem frame_unique (x : M) (hx : x ∈ B.core.baseSet i) {f g : M → F}
    (hf : ∀ᶠ y in 𝓝 x, HorizontalAt A i f y) (hg : ∀ᶠ y in 𝓝 x, HorizontalAt A i g y)
    (he : f x = g x) : f =ᶠ[𝓝 x] g := by
  obtain ⟨δ, hδ, h⟩ := near_center i x hx
  have hu := horizontal_unique (A := centered A i x)
    (fun z hz => centered_smooth A i x (h z hz)) hδ
    (frame_pullback A i hf hx) (frame_pullback A i hg hx) (by simp [he])
  have ht : Tendsto (fun y => χ x y - χ x x) (𝓝 x) (𝓝 0) := by
    simpa using (contMDiffAt_extChartAt (I := 𝕀) (n := ∞) (x := x)).continuousAt.tendsto.sub
      (tendsto_const_nhds (x := χ x x))
  filter_upwards [ht.eventually hu, (chartAt X x).open_source.mem_nhds (mem_chart_source X x)]
    with y hy hc
  simpa only [sub_add_cancel, (χ x).left_inv (show y ∈ (χ x).source by simpa using hc)] using hy

end MathlibExt.AlgebraicGeometry.HorizontalCharts
