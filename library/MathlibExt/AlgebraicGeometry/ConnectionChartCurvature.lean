/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.LocalConnectionCurvature
public import MathlibExt.AlgebraicGeometry.CurvatureIndexContractions
import MathlibExt.AlgebraicGeometry.ManifoldChernComparisonsNativeChernWeilClassIndependence
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Curvature in real manifold charts

A change of base coordinates contributes a symmetric second derivative.
A change of bundle coordinates intertwines the curvature matrices.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section

namespace MathlibExt.AlgebraicGeometry.HarmonicChernWeilFormulas

open KahlerClassGeometry SmoothHarmonicBundleGeometry ManifoldDifferentialForms Filter
open scoped ContDiff Matrix.Norms.Elementwise Topology Manifold

variable {r : ℕ}

private theorem curvature_pullback {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} {A B : E → E →L[ℝ] Matrices r} {f : E → E}
    (hf : ContDiffAt ℝ ∞ f z) (hB : ContDiffAt ℝ ∞ B (f z))
    (he : A =ᶠ[𝓝 z] fun y => (B (f y)).comp (fderiv ℝ f y)) (u v : E) :
    localCurvature A z u v = localCurvature B (f z) (fderiv ℝ f z u) (fderiv ℝ f z v) := by
  have hd := hf.differentiableAt (by simp)
  have hb := hB.differentiableAt (by simp)
  have hdA (a b : E) : fderiv ℝ A z a b =
      B (f z) (fderiv ℝ (fderiv ℝ f) z a b) +
        fderiv ℝ B (f z) (fderiv ℝ f z a) (fderiv ℝ f z b) := by
    erw [he.fderiv_eq, fderiv_clm_comp (hb.comp z hd)
        ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)),
      fderiv_comp z hb hd]
    rfl
  rw [localCurvature, localCurvature, hdA, hdA, (hf.isSymmSndFDerivAt (by simp)).eq u v,
    add_sub_add_left_eq_sub, he.self_of_nhds]
  rfl

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
local notation "E" => Coordinates n
local notation "𝕀" => 𝓘(ℝ, E)
local notation "χ" => chartAt E (M := M)

variable {B : SmoothComplexBundle n M r} (C : SmoothConnection B) {i k : Fin B.count}
  {a x : M} {z : Coordinates n}

private theorem frame_nhds (hz : z ∈ (χ a).target) (hi : (χ a).symm z ∈ B.core.baseSet i) :
    chartDomain ℝ E M (frameOpen B i) a ∈ 𝓝 z := by
  have ht := (χ a).open_target.mem_nhds hz
  have hc := (χ a).symm.continuousAt hz
  rw [chartDomain, extChartAt_target, ModelWithCorners.range_eq_univ, Set.inter_univ]
  exact Filter.inter_mem ht (hc.preimage_mem_nhds ((B.core.isOpen_baseSet i).mem_nhds hi))

/-- Near a chart point lying over a frame of a smooth complex bundle,
the inverse chart stays in that frame and the chart connection matrix
of any smooth connection is smooth. -/
public theorem chartConnectionMatrix_near (hz : z ∈ (χ a).target)
    (hi : (χ a).symm z ∈ B.core.baseSet i) :
    ∀ᶠ y in 𝓝 z, y ∈ (χ a).target ∧ (χ a).symm y ∈ B.core.baseSet i ∧
      ContDiffAt ℝ ∞ (chartConnectionMatrix B C.matrix i a) y := by
  filter_upwards [frame_nhds hz hi, (χ a).open_target.mem_nhds hz] with y hy ht
  have hm : (χ a).symm y ∈ B.core.baseSet i := hy.2
  exact ⟨ht, hm, (C.smooth i a).contDiffAt (frame_nhds ht hm)⟩

private theorem chart_matrix (hz : z ∈ (χ a).target) (hi : (χ a).symm z ∈ B.core.baseSet i) :
    chartConnectionMatrix B C.matrix i a z =
      (C.matrix i ((χ a).symm z)).comp (mfderiv 𝕀 𝕀 (χ a).symm z) := by
  have h : z ∈ chartDomain ℝ E M (frameOpen B i) a :=
    mem_of_mem_nhds (frame_nhds hz hi)
  simp only [chartConnectionMatrix, dite_eq_left h]
  rfl

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]

/-- In the centered chart of a real smooth manifold and a frame containing
the point, the native curvature of a smooth complex connection agrees with
the local curvature of its chart matrix on any two vectors. -/
public theorem curvatureValue_center (hi : x ∈ B.core.baseSet i) (u v : E) :
    curvatureValue B C.value i x u v =
      localCurvature (chartConnectionMatrix B C.matrix i x) (χ x x) u v := by
  have hx := mem_chart_source E x
  have hm := (χ x).map_source hx
  have he : (χ x).symm (χ x x) = x := (χ x).left_inv hx
  have hd := frame_nhds hm (show (χ x).symm (χ x x) ∈ B.core.baseSet i by rwa [he])
  let A := chartConnectionMatrix B C.matrix i x
  have hs : ContDiffAt ℝ ∞ A (χ x x) := (C.smooth i x).contDiffAt hd
  have h (w : E) : (fun y => chartOneFormValue B C.value i x y w) = fun y => A y w := by
    funext y
    by_cases hy : y ∈ chartDomain ℝ E M (frameOpen B i) x
    · simp only [A, chartOneFormValue, chartConnectionMatrix, dite_eq_left hy]
      rfl
    · simp [A, chartOneFormValue, chartConnectionMatrix, hy]
  have d (s t : E) : fderivWithin ℝ (fun y => chartOneFormValue B C.value i x y t)
      (chartDomain ℝ E M (frameOpen B i) x) (χ x x) s = fderiv ℝ A (χ x x) s t := by
    rw [h, fderivWithin_of_mem_nhds hd,
      fderiv_clm_apply (hs.differentiableAt (by simp)) (differentiableAt_const t)]
    simp
  have e : A (χ x x) = C.matrix i x := by
    rw [show A (χ x x) = _ from chart_matrix C hm (by rwa [he]), he]
    have hsym := mfderivWithin_range_extChartAt_symm (I := 𝕀) (x := x)
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hsym
    change mfderiv 𝕀 𝕀 (χ x).symm (χ x x) = ContinuousLinearMap.id ℝ E at hsym
    rw [hsym]
    rfl
  simp only [curvatureValue, exteriorOneForm, mfderiv_extChartAt_self, localCurvature]
  change fderivWithin ℝ _ _ (χ x x) u - fderivWithin ℝ _ _ (χ x x) v +
    C.matrix i x u * C.matrix i x v - C.matrix i x v * C.matrix i x u =
      fderiv ℝ A (χ x x) u v - fderiv ℝ A (χ x x) v u + A (χ x x) u * A (χ x x) v -
        A (χ x x) v * A (χ x x) u
  rw [d, d, e]
  rfl

/-- For a smooth complex bundle and connection on a real smooth manifold,
pulling the native curvature into any chart gives the local curvature of
the chart connection matrix wherever the inverse chart lies in the frame. -/
public theorem curvatureValue_chart (hz : z ∈ (χ a).target)
    (hi : (χ a).symm z ∈ B.core.baseSet i) (u v : E) :
    curvatureValue B C.value i ((χ a).symm z)
        (mfderiv 𝕀 𝕀 (χ a).symm z u) (mfderiv 𝕀 𝕀 (χ a).symm z v) =
      localCurvature (chartConnectionMatrix B C.matrix i a) z u v := by
  let x := (χ a).symm z
  have hx := mem_chart_source E x
  have hf := (contMDiffOn_chart_symm (I := 𝕀) (n := ∞) (x := a)).contMDiffAt
    ((χ a).open_target.mem_nhds hz)
  have hg := (contMDiffOn_chart (I := 𝕀) (n := ∞) (x := x)).contMDiffAt
    ((χ x).open_source.mem_nhds hx)
  have hs := (C.smooth i x).contDiffAt (frame_nhds ((χ x).map_source hx)
    (show (χ x).symm (χ x x) ∈ B.core.baseSet i by rwa [(χ x).left_inv hx]))
  have hd : ∀ᶠ y in 𝓝 z, fderiv ℝ ((χ x) ∘ (χ a).symm) y =
      (mfderiv 𝕀 𝕀 (χ x) ((χ a).symm y)).comp (mfderiv 𝕀 𝕀 (χ a).symm y) := by
    filter_upwards [(χ a).open_target.mem_nhds hz, hf.continuousAt.preimage_mem_nhds
      ((χ x).open_source.mem_nhds hx)] with y hy hy'
    have f := (contMDiffOn_chart_symm (I := 𝕀) (n := ∞) (x := a)).contMDiffAt
      ((χ a).open_target.mem_nhds hy)
    have g := (contMDiffOn_chart (I := 𝕀) (n := ∞) (x := x)).contMDiffAt
      ((χ x).open_source.mem_nhds hy')
    have h := mfderiv_comp y (g.mdifferentiableAt (by simp)) (f.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact h
  have he : chartConnectionMatrix B C.matrix i a =ᶠ[𝓝 z] fun y =>
      (chartConnectionMatrix B C.matrix i x (χ x ((χ a).symm y))).comp
        (fderiv ℝ ((χ x) ∘ (χ a).symm) y) := by
    filter_upwards [hd, (χ a).open_target.mem_nhds hz, frame_nhds hz hi,
      hf.continuousAt.preimage_mem_nhds ((χ x).open_source.mem_nhds hx)] with y dy ht hy hy'
    have hm : (χ a).symm y ∈ B.core.baseSet i := hy.2
    have hinv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝕀)
      (x := x) (y := (χ a).symm y) (by rw [extChartAt_source]; exact hy')
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hinv
    rw [chart_matrix C ht hm, chart_matrix C ((χ x).map_source hy')
      (show (χ x).symm (χ x ((χ a).symm y)) ∈ B.core.baseSet i by rwa [(χ x).left_inv hy']),
      (χ x).left_inv hy', dy]
    ext w : 1
    exact congrArg (C.matrix i ((χ a).symm y))
      (DFunLike.congr_fun hinv (mfderiv 𝕀 𝕀 (χ a).symm y w)).symm
  have h := curvature_pullback (hg.comp z hf).contDiffAt hs he u v
  have hid := mfderiv_extChartAt_self (I := 𝕀) (x := x)
  change mfderiv 𝕀 𝕀 (χ x) x = ContinuousLinearMap.id ℝ E at hid
  erw [curvatureValue_center C hi, h, hd.self_of_nhds, hid]
  rfl

private theorem chart_transition (hz : z ∈ (χ a).target)
    (hx : (χ a).symm z ∈ B.core.baseSet i ∩ B.core.baseSet k) (v : E) :
    let Q := transitionMatrix B i k ∘ (χ a).symm
    Q z * chartConnectionMatrix B C.matrix k a z v =
      chartConnectionMatrix B C.matrix i a z v * Q z + fderiv ℝ Q z v := by
  let Q := transitionMatrix B i k ∘ (χ a).symm
  have hf := (contMDiffOn_chart_symm (I := 𝕀) (n := ∞) (x := a)).contMDiffAt
    ((χ a).open_target.mem_nhds hz)
  have hd := mfderiv_comp z
    ((contMDiffAt_transitionMatrix B hx.1 hx.2).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  have he : fderiv ℝ Q z v = mfderiv 𝕀 𝓘(ℝ, Matrices r) (transitionMatrix B i k)
      ((χ a).symm z) (mfderiv 𝕀 𝕀 (χ a).symm z v) := DFunLike.congr_fun hd v
  dsimp only
  rw [chart_matrix C hz hx.1, chart_matrix C hz hx.2, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, C.transition i k _ hx,
    mfderivWithin_of_isOpen ((B.core.isOpen_baseSet i).inter (B.core.isOpen_baseSet k)) hx,
    he]
  simp only [Function.comp_apply, mul_add, ← mul_assoc,
    (inv_transitionMatrix B hx.1 hx.2).1, one_mul]
  rfl

/-- In the intersection of two frames of a smooth complex bundle over a real
smooth manifold, the transition matrix intertwines the two native curvature
values of the same smooth connection on every pair of tangent vectors. -/
public theorem curvatureValue_intertwine (hx : x ∈ B.core.baseSet i ∩ B.core.baseSet k)
    (u v : E) :
    transitionMatrix B i k x * curvatureValue B C.value k x u v =
      curvatureValue B C.value i x u v * transitionMatrix B i k x := by
  have hm := (χ x).map_source (mem_chart_source E x)
  have he := (χ x).left_inv (mem_chart_source E x)
  have h : (χ x).symm (χ x x) ∈ B.core.baseSet i ∩ B.core.baseSet k := by rwa [he]
  have hi := frame_nhds hm h.1
  have hk := frame_nhds hm h.2
  let Q := transitionMatrix B i k ∘ (χ x).symm
  have hf := (contMDiffOn_chart_symm (I := 𝕀) (n := ∞) (x := x)).contMDiffAt
    ((χ x).open_target.mem_nhds hm)
  have hq : ContDiffAt ℝ ∞ Q (χ x x) :=
    ((contMDiffAt_transitionMatrix B h.1 h.2).comp _ hf).contDiffAt
  have hg : ∀ᶠ y in 𝓝 (χ x x), ∀ w, Q y * chartConnectionMatrix B C.matrix k x y w =
      chartConnectionMatrix B C.matrix i x y w * Q y + fderiv ℝ Q y w := by
    filter_upwards [hi, hk, (χ x).open_target.mem_nhds hm] with y yi yk hy
    exact chart_transition C hy ⟨yi.2, yk.2⟩
  have ht := localCurvature_intertwine ((C.smooth i x).contDiffAt hi)
    ((C.smooth k x).contDiffAt hk) hq hg u v
  rw [curvatureValue_center C hx.1, curvatureValue_center C hx.2]
  simpa only [Q, Function.comp_apply, he] using ht

/-- For a smooth complex bundle with smooth connection on a real smooth
manifold, all Chern–Weil coefficients agree in two frames at any point
of their overlap and on every tuple of tangent vectors. -/
public theorem chernWeilValue_eq_of_mem (hx : x ∈ B.core.baseSet i ∩ B.core.baseSet k)
    (j : ℕ) (v : Fin (2 * j) → E) :
    chernWeilValue B C j k x v = chernWeilValue B C j i x v :=
  chernWeilPolynomial_intertwine (Matrix.isUnit_det_of_right_inverse
    (inv_transitionMatrix B hx.1 hx.2).1) (curvatureValue_intertwine C hx) v

end MathlibExt.AlgebraicGeometry.HarmonicChernWeilFormulas
