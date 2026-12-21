/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Nonsingular complex plane curves are complex manifolds

Let `f : ℂ × ℂ → ℂ` be analytic at every point of its zero set `{p | f p = 0}`, and nonsingular
there: `fderiv ℂ f p ≠ 0` whenever `f p = 0`, that is, the two partial derivatives of `f` do not
both vanish at `p` (`ComplexPlaneCurve.fderiv_ne_zero_iff`). Then the zero set
`ComplexPlaneCurve.ZeroSet f` is a one-dimensional analytic complex manifold.

## Main definitions and results

* `ComplexPlaneCurve.chartedSpace hf hreg : ChartedSpace ℂ (ZeroSet f)`: near a point where the
  partial derivative in the second variable does not vanish, the holomorphic implicit function
  theorem writes the zero set as the graph `w = ψ z` of an analytic function, and the chart is the
  first coordinate `z`; otherwise the roles of the coordinates are exchanged
  (`ComplexPlaneCurve.chartAt_eq_fst_of_fderiv_apply_snd_ne_zero`,
  `ComplexPlaneCurve.chartAt_eq_snd_of_fderiv_apply_snd_eq_zero`).
* `ComplexPlaneCurve.isManifold hf hreg`: with these charts, the zero set is an analytic manifold
  modelled on `ℂ`: every transition map is a coordinate of `z ↦ (z, ψ z)` or `w ↦ (ψ w, w)`.
* `ComplexPlaneCurve.chartAt_symm_apply_fst`, `ComplexPlaneCurve.chartAt_symm_apply_snd`: the
  inverse of a chart is a parametrization of the zero set by the corresponding coordinate.
* `ComplexPlaneCurve.contMDiff_val`: the inclusion of the zero set into `ℂ × ℂ` is analytic.
* `ComplexPlaneCurve.isManifold_polynomial`: the special case of an affine plane curve
  `P (z, w) = 0` for a polynomial `P : MvPolynomial (Fin 2) ℂ` such that at every point of the
  curve one of the partial derivatives `pderiv 0 P`, `pderiv 1 P` does not vanish, with the charts
  of `ComplexPlaneCurve.polynomialChartedSpace`. The partial derivatives of `f` that select the
  charts are computed by `ComplexPlaneCurve.fderiv_polynomialFun_apply_fst` and
  `ComplexPlaneCurve.fderiv_polynomialFun_apply_snd`.

The zero set is Hausdorff and second countable as a subspace of `ℂ × ℂ`. It need not be connected,
so it is a disjoint union of Riemann surfaces rather than a Riemann surface in general.

The charted-space structure depends on the analyticity and nonsingularity hypotheses, so it is a
definition rather than an instance; use it with `letI := ComplexPlaneCurve.chartedSpace hf hreg`.

## References

* R. Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter I, Section 2: Definition 2.2 (nonsingular plane
  curves) and the complex-manifold part of Theorem 2.3 (the book assumes connectedness to obtain a
  Riemann surface); the holomorphic implicit function theorem (Theorem 2.1) is Mathlib's.
* The charts of a nonsingular plane curve are adapted from a Lean formalization by Tsutomu Okano
  (toskua).
-/

@[expose] public section

open Set Filter
open scoped Manifold Topology ContDiff

namespace ComplexPlaneCurve

/-- The zero set `{p | f p = 0}` of a function `f : ℂ × ℂ → ℂ`, as a type. -/
abbrev ZeroSet (f : ℂ × ℂ → ℂ) : Type := {p : ℂ × ℂ // f p = 0}

variable {f : ℂ × ℂ → ℂ}

/-! ### Nonsingularity -/

/-- A continuous linear map `𝕜 × 𝕜 →L[𝕜] 𝕜` is zero if and only if it vanishes on `(1, 0)` and
`(0, 1)`. -/
private theorem clm_eq_zero_iff {𝕜 : Type*} [NontriviallyNormedField 𝕜] (φ : 𝕜 × 𝕜 →L[𝕜] 𝕜) :
    φ = 0 ↔ φ (1, 0) = 0 ∧ φ (0, 1) = 0 := by
  refine ⟨fun h ↦ by simp [h], fun ⟨h₁, h₂⟩ ↦ ?_⟩
  ext
  · simpa using h₁
  · simpa using h₂

/-- **Nonsingularity in terms of partial derivatives.** Let `𝕜` be a nontrivially normed field. If
`φ : 𝕜 × 𝕜 → 𝕜` is differentiable at `p`, then `fderiv 𝕜 φ p ≠ 0` if and only if one of the
partial derivatives `deriv (fun z ↦ φ (z, p.2)) p.1` and `deriv (fun w ↦ φ (p.1, w)) p.2` is
nonzero. -/
theorem fderiv_ne_zero_iff {𝕜 : Type*} [NontriviallyNormedField 𝕜] {φ : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜}
    (hfd : DifferentiableAt 𝕜 φ p) :
    fderiv 𝕜 φ p ≠ 0 ↔
      deriv (fun z ↦ φ (z, p.2)) p.1 ≠ 0 ∨ deriv (fun w ↦ φ (p.1, w)) p.2 ≠ 0 := by
  have h₁ : HasDerivAt (fun z ↦ φ (z, p.2)) (fderiv 𝕜 φ p (1, 0)) p.1 := by
    have := HasFDerivAt.comp_hasDerivAt p.1 hfd.hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))
    simpa [Function.comp_def] using this
  have h₂ : HasDerivAt (fun w ↦ φ (p.1, w)) (fderiv 𝕜 φ p (0, 1)) p.2 := by
    have := HasFDerivAt.comp_hasDerivAt p.2 hfd.hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))
    simpa [Function.comp_def] using this
  rw [h₁.deriv, h₂.deriv, Ne, clm_eq_zero_iff, not_and_or]

/-- A nonzero continuous linear map `ℂ →L[ℂ] ℂ` is invertible. -/
private theorem isInvertible_of_ne_zero {φ : ℂ →L[ℂ] ℂ} (hφ : φ ≠ 0) : φ.IsInvertible := by
  have h1 : φ 1 ≠ 0 := fun h ↦ hφ (by ext; simpa using h)
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ h1), ?_⟩
  ext
  simp

/-! ### Local graphs -/

/-- **Local graph.** Let `g : ℂ × ℂ → ℂ` be analytic at `u` with `g u = 0` and with nonzero
partial derivative in the second variable. Then near `u` the zero set of `g` is the graph of an
analytic function `ψ` on an open set `W`, with values in an open set `B`. -/
private theorem exists_localGraph {g : ℂ × ℂ → ℂ} {u : ℂ × ℂ} (hg : AnalyticAt ℂ g u)
    (hgu : g u = 0) (h₂ : fderiv ℂ g u (0, 1) ≠ 0) :
    ∃ W B : Set ℂ, ∃ ψ : ℂ → ℂ, IsOpen W ∧ IsOpen B ∧ u.1 ∈ W ∧ u.2 ∈ B ∧
      AnalyticOnNhd ℂ ψ W ∧ MapsTo ψ W B ∧ ∀ v ∈ W ×ˢ B, g v = 0 ↔ ψ v.1 = v.2 := by
  have cdf : ContDiffAt ℂ ω g u := hg.contDiffAt
  have hinv : (fderiv ℂ g u ∘L .inr ℂ ℂ ℂ).IsInvertible :=
    isInvertible_of_ne_zero fun h ↦ h₂ (by simpa using congrArg (· 1) h)
  set ψ := cdf.implicitFunction (by simp) hinv
  have hψu : ψ u.1 = u.2 := cdf.implicitFunction_apply_self _ hinv
  have hψan : AnalyticAt ℂ ψ u.1 :=
    (cdf.contDiffAt_implicitFunction (by simp) hinv).analyticAt
  have hiff := cdf.eventually_apply_eq_iff_implicitFunction (by simp) hinv
  rw [hgu, nhds_prod_eq] at hiff
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.mp hiff
  obtain ⟨B, hBV, hBo, huB⟩ := mem_nhds_iff.mp hV
  obtain ⟨A, hAan, hAo, huA⟩ := eventually_nhds_iff.mp (hψan.eventually_analyticAt.and hU)
  have hψc : ContinuousOn ψ A := fun z hz ↦ (hAan z hz).1.continuousAt.continuousWithinAt
  refine ⟨A ∩ ψ ⁻¹' B, B, ψ, hψc.isOpen_inter_preimage hAo hBo, hBo, ⟨huA, by rwa [mem_preimage,
    hψu]⟩, huB, fun z hz ↦ (hAan z hz.1).1, fun z hz ↦ hz.2, fun v hv ↦ ?_⟩
  exact hUV ⟨(hAan v.1 hv.1.1).2, hBV hv.2⟩

open Classical in
/-- The coordinate change of the chart at `p`: the identity if the partial derivative of `f` in the
second variable does not vanish at `p`, and the exchange of the factors otherwise. -/
private noncomputable def coordChange (p : ZeroSet f) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  if fderiv ℂ f p.1 (0, 1) ≠ 0 then .refl ℂ _ else .prodComm ℂ ℂ ℂ

private theorem coordChange_of_ne {p : ZeroSet f} (h : fderiv ℂ f p.1 (0, 1) ≠ 0) :
    coordChange p = .refl ℂ _ := by
  classical
  exact ite_eq_left h

private theorem coordChange_of_eq {p : ZeroSet f} (h : fderiv ℂ f p.1 (0, 1) = 0) :
    coordChange p = .prodComm ℂ ℂ ℂ := by
  classical
  exact ite_eq_right (not_not.mpr h)

/-- The local graph at a point of the zero set: after the coordinate change `L = coordChange p`,
the zero set of `f ∘ L` is, near `L.symm p`, the graph of an analytic function. -/
private theorem exists_graphData (hf : ∀ p, f p = 0 → AnalyticAt ℂ f p)
    (hreg : ∀ p, f p = 0 → fderiv ℂ f p ≠ 0) (p : ZeroSet f) :
    ∃ W B : Set ℂ, ∃ ψ : ℂ → ℂ, IsOpen W ∧ IsOpen B ∧ ((coordChange p).symm p.1).1 ∈ W ∧
      ((coordChange p).symm p.1).2 ∈ B ∧ AnalyticOnNhd ℂ ψ W ∧ MapsTo ψ W B ∧
      ∀ v ∈ W ×ˢ B, f (coordChange p v) = 0 ↔ ψ v.1 = v.2 := by
  have han := hf p.1 p.2
  by_cases h₂ : fderiv ℂ f p.1 (0, 1) ≠ 0
  · rw [coordChange_of_ne h₂]
    simpa using exists_localGraph han p.2 h₂
  · have h₂' : fderiv ℂ f p.1 (0, 1) = 0 := not_not.mp h₂
    have h₁ : fderiv ℂ f p.1 (1, 0) ≠ 0 := by
      have hne := hreg p.1 p.2
      rw [Ne, clm_eq_zero_iff, not_and_or] at hne
      exact hne.resolve_right (not_not.mpr h₂')
    rw [coordChange_of_eq h₂']
    set L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := .prodComm ℂ ℂ ℂ
    have hLp : L (L.symm p.1) = p.1 := L.apply_symm_apply _
    have hgan : AnalyticAt ℂ (f ∘ L) (L.symm p.1) :=
      (hLp ▸ han).comp (L.toContinuousLinearMap.analyticAt _)
    have hd : fderiv ℂ (f ∘ L) (L.symm p.1) (0, 1) = fderiv ℂ f p.1 (1, 0) := by
      rw [L.comp_right_fderiv, hLp]
      rfl
    exact exists_localGraph (g := f ∘ L) hgan (by simp [hLp, p.2]) (by rwa [hd])

/-! ### Charts -/

variable (hf : ∀ p, f p = 0 → AnalyticAt ℂ f p) (hreg : ∀ p, f p = 0 → fderiv ℂ f p ≠ 0)

/-- The domain `W` of the local graph at `p`. -/
private noncomputable def graphDom (p : ZeroSet f) : Set ℂ :=
  (exists_graphData hf hreg p).choose

/-- The range `B` of the local graph at `p`. -/
private noncomputable def graphCod (p : ZeroSet f) : Set ℂ :=
  (exists_graphData hf hreg p).choose_spec.choose

/-- The function `ψ` of the local graph at `p`. -/
private noncomputable def graphFun (p : ZeroSet f) : ℂ → ℂ :=
  (exists_graphData hf hreg p).choose_spec.choose_spec.choose

private theorem graph_spec (p : ZeroSet f) :
    IsOpen (graphDom hf hreg p) ∧ IsOpen (graphCod hf hreg p) ∧
      ((coordChange p).symm p.1).1 ∈ graphDom hf hreg p ∧
      ((coordChange p).symm p.1).2 ∈ graphCod hf hreg p ∧
      AnalyticOnNhd ℂ (graphFun hf hreg p) (graphDom hf hreg p) ∧
      MapsTo (graphFun hf hreg p) (graphDom hf hreg p) (graphCod hf hreg p) ∧
      ∀ v ∈ graphDom hf hreg p ×ˢ graphCod hf hreg p,
        f (coordChange p v) = 0 ↔ graphFun hf hreg p v.1 = v.2 :=
  (exists_graphData hf hreg p).choose_spec.choose_spec.choose_spec

/-- The parametrization `z ↦ L (z, ψ z)` of the zero set near `p`. -/
private noncomputable def param (p : ZeroSet f) (z : ℂ) : ℂ × ℂ :=
  coordChange p (z, graphFun hf hreg p z)

private theorem param_mem (p : ZeroSet f) {z : ℂ} (hz : z ∈ graphDom hf hreg p) :
    f (param hf hreg p z) = 0 :=
  ((graph_spec hf hreg p).2.2.2.2.2.2 (z, graphFun hf hreg p z)
    ⟨hz, (graph_spec hf hreg p).2.2.2.2.2.1 hz⟩).mpr rfl

private theorem analyticOnNhd_param (p : ZeroSet f) :
    AnalyticOnNhd ℂ (param hf hreg p) (graphDom hf hreg p) := fun z hz ↦
  (coordChange p).toContinuousLinearMap.analyticAt _ |>.comp
    (analyticAt_id.prod ((graph_spec hf hreg p).2.2.2.2.1 z hz))

open Classical in
/-- The chart of the zero set at `p`: the first coordinate after the coordinate change `L`, defined
on the part of the zero set where it is the graph of `ψ`. -/
private noncomputable def chart (p : ZeroSet f) : OpenPartialHomeomorph (ZeroSet f) ℂ where
  toFun q := ((coordChange p).symm q.1).1
  invFun z := if hz : z ∈ graphDom hf hreg p then ⟨param hf hreg p z, param_mem hf hreg p hz⟩
    else p
  source := {q | (coordChange p).symm q.1 ∈ graphDom hf hreg p ×ˢ graphCod hf hreg p}
  target := graphDom hf hreg p
  map_source' q hq := hq.1
  map_target' z hz := by
    simp only [hz, ↓reduceDIte, mem_ofPred_eq, param, ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨hz, (graph_spec hf hreg p).2.2.2.2.2.1 hz⟩
  left_inv' q hq := by
    simp only [hq.1, ↓reduceDIte]
    have h := ((graph_spec hf hreg p).2.2.2.2.2.2 _ hq).mp (by simpa using q.2)
    apply Subtype.ext
    simp only [param, h]
    exact (coordChange p).apply_symm_apply q.1
  right_inv' z hz := by simp [hz, param]
  open_source := ((graph_spec hf hreg p).1.prod (graph_spec hf hreg p).2.1).preimage
    ((coordChange p).symm.continuous.comp continuous_subtype_val)
  open_target := (graph_spec hf hreg p).1
  continuousOn_toFun := (continuous_fst.comp ((coordChange p).symm.continuous.comp
    continuous_subtype_val)).continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert ((analyticOnNhd_param hf hreg p).continuousOn.domRestrict).subtype_mk
      (p := fun q : ℂ × ℂ ↦ f q = 0) (fun z ↦ param_mem hf hreg p z.2) using 1
    funext z
    simp [z.2]

private theorem chart_symm_apply (p : ZeroSet f) {z : ℂ} (hz : z ∈ graphDom hf hreg p) :
    ((chart hf hreg p).symm z : ℂ × ℂ) = param hf hreg p z := by
  simp [chart, hz]

/-- The charted-space structure on the zero set of `f`, for `f` complex analytic at every zero of
`f` (`hf`) and with nonzero derivative at every zero (`hreg`): the chart at `p` is the first
coordinate, if the partial derivative of `f` in the second variable does not vanish at `p` (the zero
set is then locally the graph of an analytic function of the first coordinate), and the second
coordinate otherwise. -/
@[no_expose, instance_reducible]
noncomputable def chartedSpace : ChartedSpace ℂ (ZeroSet f) where
  atlas := range (chart hf hreg)
  chartAt := chart hf hreg
  mem_chart_source p := ⟨(graph_spec hf hreg p).2.2.1, (graph_spec hf hreg p).2.2.2.1⟩
  chart_mem_atlas p := mem_range_self p

/-- **The chart in the first coordinate.** For `f` analytic with nonzero derivative at every zero,
use the distinguished charts of `ComplexPlaneCurve.chartedSpace hf hreg`. If the partial derivative
of `f` in the second variable does not vanish at `p`, the chart at `p` is the first coordinate
`q ↦ q.1.1`. -/
theorem chartAt_eq_fst_of_fderiv_apply_snd_ne_zero {p : ZeroSet f}
    (h : fderiv ℂ f p.1 (0, 1) ≠ 0) :
    (letI := chartedSpace hf hreg; ⇑(chartAt ℂ p)) = fun q : ZeroSet f ↦ q.1.1 := by
  funext q
  change ((coordChange p).symm q.1).1 = _
  rw [coordChange_of_ne h]
  rfl

/-- **The chart in the second coordinate.** For `f` analytic with nonzero derivative at every zero,
use the distinguished charts of `ComplexPlaneCurve.chartedSpace hf hreg`. If the partial derivative
of `f` in the second variable vanishes at `p`, the chart at `p` is the second coordinate
`q ↦ q.1.2`. -/
theorem chartAt_eq_snd_of_fderiv_apply_snd_eq_zero {p : ZeroSet f}
    (h : fderiv ℂ f p.1 (0, 1) = 0) :
    (letI := chartedSpace hf hreg; ⇑(chartAt ℂ p)) = fun q : ZeroSet f ↦ q.1.2 := by
  funext q
  change ((coordChange p).symm q.1).1 = _
  rw [coordChange_of_eq h]
  rfl

/-- For `f` analytic with nonzero derivative at every zero, use the distinguished charts of
`ComplexPlaneCurve.chartedSpace hf hreg`. These charts are coordinate projections: each of them is
the restriction of the first or of the second coordinate of `ℂ × ℂ`. -/
theorem chartAt_eq_fst_or_snd (p : ZeroSet f) :
    (letI := chartedSpace hf hreg; ⇑(chartAt ℂ p)) = (fun q : ZeroSet f ↦ q.1.1) ∨
      (letI := chartedSpace hf hreg; ⇑(chartAt ℂ p)) = (fun q : ZeroSet f ↦ q.1.2) := by
  by_cases h : fderiv ℂ f p.1 (0, 1) ≠ 0
  · exact Or.inl (chartAt_eq_fst_of_fderiv_apply_snd_ne_zero hf hreg h)
  · exact Or.inr (chartAt_eq_snd_of_fderiv_apply_snd_eq_zero hf hreg (not_not.mp h))

/-- For `f` analytic with nonzero derivative at every zero, use the distinguished charts of
`ComplexPlaneCurve.chartedSpace hf hreg`. The inverse of the chart at `p` is a parametrization of
the zero set near `p` by the first coordinate, when the partial derivative of `f` in the second
variable does not vanish at `p`: for `z` in the target, `(chartAt ℂ p).symm z` has first coordinate
`z`. -/
theorem chartAt_symm_apply_fst {p : ZeroSet f} (h : fderiv ℂ f p.1 (0, 1) ≠ 0) {z : ℂ}
    (hz : z ∈ (letI := chartedSpace hf hreg; (chartAt ℂ p).target)) :
    (letI := chartedSpace hf hreg; ((chartAt ℂ p).symm z : ℂ × ℂ)).1 = z := by
  let := chartedSpace hf hreg
  have h1 := (chartAt ℂ p).right_inv hz
  rw [chartAt_eq_fst_of_fderiv_apply_snd_ne_zero hf hreg h] at h1
  exact h1

/-- For `f` analytic with nonzero derivative at every zero, use the distinguished charts of
`ComplexPlaneCurve.chartedSpace hf hreg`. The inverse of the chart at `p` is a parametrization of
the zero set near `p` by the second coordinate, when the partial derivative of `f` in the second
variable vanishes at `p`: for `z` in the target, `(chartAt ℂ p).symm z` has second coordinate
`z`. -/
theorem chartAt_symm_apply_snd {p : ZeroSet f} (h : fderiv ℂ f p.1 (0, 1) = 0) {z : ℂ}
    (hz : z ∈ (letI := chartedSpace hf hreg; (chartAt ℂ p).target)) :
    (letI := chartedSpace hf hreg; ((chartAt ℂ p).symm z : ℂ × ℂ)).2 = z := by
  let := chartedSpace hf hreg
  have h1 := (chartAt ℂ p).right_inv hz
  rw [chartAt_eq_snd_of_fderiv_apply_snd_eq_zero hf hreg h] at h1
  exact h1

/-- **Nonsingular analytic plane curves are complex manifolds.** Let `f : ℂ × ℂ → ℂ` be analytic
at every point of its zero set, with `fderiv ℂ f p ≠ 0` whenever `f p = 0`. Then, with the charts
of `chartedSpace hf hreg`, the zero set of `f` is an analytic manifold modelled on `ℂ`. -/
theorem isManifold : letI := chartedSpace hf hreg; IsManifold 𝓘(ℂ) ω (ZeroSet f) := by
  let := chartedSpace hf hreg
  refine isManifold_of_contDiffOn 𝓘(ℂ) ω (ZeroSet f) fun e e' he he' ↦ ?_
  obtain ⟨p, rfl⟩ := he
  obtain ⟨p', rfl⟩ := he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id_eq, id_eq, range_id, inter_univ]
  -- On the source, the transition map is a coordinate of `z ↦ L' ⁻¹ (L (z, ψ z))`.
  have hsub : ((chart hf hreg p).symm ≫ₕ chart hf hreg p').source ⊆ graphDom hf hreg p :=
    fun z hz ↦ hz.1
  have han : ContDiffOn ℂ ω (fun z ↦ ((coordChange p').symm (param hf hreg p z)).1)
      (graphDom hf hreg p) :=
    (AnalyticOnNhd.contDiffOn_of_completeSpace fun z hz ↦
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
        (coordChange p').symm.toContinuousLinearMap).analyticAt _ |>.comp
          (analyticOnNhd_param hf hreg p z hz))
  refine (han.mono hsub).congr fun z hz ↦ ?_
  simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
  rw [← chart_symm_apply hf hreg p (hsub hz)]
  rfl

/-- The inclusion of the zero set of `f` into `ℂ × ℂ` is analytic for the charts of
`chartedSpace hf hreg`. -/
theorem contMDiff_val :
    letI := chartedSpace hf hreg;
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω (Subtype.val : ZeroSet f → ℂ × ℂ) := by
  let := chartedSpace hf hreg
  intro p
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans_symm,
    modelWithCornersSelf_coe, range_id, PartialEquiv.coe_trans, OpenPartialHomeomorph.toFun_eq_coe,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm, Function.comp_id, chartAt_self_eq,
    OpenPartialHomeomorph.refl_apply]
  have hp : chartAt ℂ p p ∈ graphDom hf hreg p := (graph_spec hf hreg p).2.2.1
  have han := (analyticOnNhd_param hf hreg p _ hp).contDiffAt (n := ω)
  refine (han.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(graph_spec hf hreg p).1.mem_nhds hp] with z hz
  exact chart_symm_apply hf hreg p hz

/-! ### Affine plane curves -/

section Polynomial

open MvPolynomial

/-- Differentiating a polynomial function in one variable gives the partial derivative. -/
private theorem hasDerivAt_eval_update {σ : Type*} [DecidableEq σ] (P : MvPolynomial σ ℂ)
    (v : σ → ℂ) (j : σ) :
    HasDerivAt (fun t ↦ eval (Function.update v j t) P) (eval v (pderiv j P)) (v j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (v j) a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have hX : HasDerivAt (fun t ↦ Function.update v j t i) (Pi.single (M := fun _ ↦ ℂ) j 1 i)
        (v j) := by
      by_cases h : i = j
      · subst h
        simpa using hasDerivAt_id' (v i)
      · simpa [Function.update_of_ne h, h] using hasDerivAt_const (v j) (v i)
    have := hp.mul hX
    simp only [map_mul, eval_X, pderiv_mul, pderiv_X, map_add]
    convert this using 1
    rw [Function.update_eq_self]
    by_cases h : i = j
    · subst h
      simp
    · simp [h]

/-- The polynomial function `(z, w) ↦ P (z, w)` of a polynomial `P` in two variables. -/
noncomputable def polynomialFun (P : MvPolynomial (Fin 2) ℂ) (p : ℂ × ℂ) : ℂ :=
  eval ![p.1, p.2] P

/-- A polynomial function is analytic. -/
theorem analyticAt_polynomialFun (P : MvPolynomial (Fin 2) ℂ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (polynomialFun P) p := by
  have h : ∀ i, AnalyticAt ℂ (fun q : ℂ × ℂ ↦ (![q.1, q.2] : Fin 2 → ℂ) i) p := fun i ↦ by
    fin_cases i
    · exact analyticAt_fst
    · exact analyticAt_snd
  exact AnalyticAt.aeval_mvPolynomial h P

/-- **Nonsingular points of a plane curve.** The derivative of the polynomial function of `P` at
`(z, w)` is nonzero exactly when one of the partial derivatives `pderiv 0 P` and `pderiv 1 P` does
not vanish at `(z, w)`. -/
theorem fderiv_polynomialFun_ne_zero_iff (P : MvPolynomial (Fin 2) ℂ) (p : ℂ × ℂ) :
    fderiv ℂ (polynomialFun P) p ≠ 0 ↔
      eval ![p.1, p.2] (pderiv 0 P) ≠ 0 ∨ eval ![p.1, p.2] (pderiv 1 P) ≠ 0 := by
  rw [fderiv_ne_zero_iff (analyticAt_polynomialFun P p).differentiableAt]
  have h₀ := hasDerivAt_eval_update P ![p.1, p.2] 0
  have h₁ := hasDerivAt_eval_update P ![p.1, p.2] 1
  have e₀ : (fun z ↦ polynomialFun P (z, p.2)) =
      fun t ↦ eval (Function.update ![p.1, p.2] 0 t) P := by
    funext t
    simp only [polynomialFun]
    congr 2
    funext i
    fin_cases i <;> simp
  have e₁ : (fun w ↦ polynomialFun P (p.1, w)) =
      fun t ↦ eval (Function.update ![p.1, p.2] 1 t) P := by
    funext t
    simp only [polynomialFun]
    congr 2
    funext i
    fin_cases i <;> simp
  rw [e₀, e₁]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
  rw [h₀.deriv, h₁.deriv]

/-- The partial derivative in the first variable: `fderiv ℂ (polynomialFun P) p (1, 0)` is the value
of `pderiv 0 P` at `(z, w) = p`. -/
theorem fderiv_polynomialFun_apply_fst (P : MvPolynomial (Fin 2) ℂ) (p : ℂ × ℂ) :
    fderiv ℂ (polynomialFun P) p (1, 0) = eval ![p.1, p.2] (pderiv 0 P) := by
  have h := HasFDerivAt.comp_hasDerivAt p.1
    (analyticAt_polynomialFun P p).differentiableAt.hasFDerivAt
    (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))
  have h₀ := hasDerivAt_eval_update P ![p.1, p.2] 0
  have e₀ : (polynomialFun P ∘ fun z ↦ (id z, p.2)) =
      fun t ↦ eval (Function.update ![p.1, p.2] 0 t) P := by
    funext t
    simp only [Function.comp_apply, id, polynomialFun]
    congr 2
    funext i
    fin_cases i <;> simp
  rw [e₀] at h
  simp only [Matrix.cons_val_zero] at h₀
  simpa using h.unique h₀

/-- The partial derivative in the second variable: `fderiv ℂ (polynomialFun P) p (0, 1)` is the
value of `pderiv 1 P` at `(z, w) = p`. -/
theorem fderiv_polynomialFun_apply_snd (P : MvPolynomial (Fin 2) ℂ) (p : ℂ × ℂ) :
    fderiv ℂ (polynomialFun P) p (0, 1) = eval ![p.1, p.2] (pderiv 1 P) := by
  have h := HasFDerivAt.comp_hasDerivAt p.2
    (analyticAt_polynomialFun P p).differentiableAt.hasFDerivAt
    (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))
  have h₁ := hasDerivAt_eval_update P ![p.1, p.2] 1
  have e₁ : (polynomialFun P ∘ fun w ↦ (p.1, id w)) =
      fun t ↦ eval (Function.update ![p.1, p.2] 1 t) P := by
    funext t
    simp only [Function.comp_apply, id, polynomialFun]
    congr 2
    funext i
    fin_cases i <;> simp
  rw [e₁] at h
  simp only [Matrix.cons_val_one] at h₁
  simpa using h.unique h₁

variable (P : MvPolynomial (Fin 2) ℂ)
  (hP : ∀ p : ℂ × ℂ, polynomialFun P p = 0 →
    eval ![p.1, p.2] (pderiv 0 P) ≠ 0 ∨ eval ![p.1, p.2] (pderiv 1 P) ≠ 0)

/-- The charted-space structure on a nonsingular affine plane curve `P (z, w) = 0`, where at every
point of the curve one of the partial derivatives of `P` does not vanish. -/
@[instance_reducible]
noncomputable def polynomialChartedSpace : ChartedSpace ℂ (ZeroSet (polynomialFun P)) :=
  chartedSpace (fun p _ ↦ analyticAt_polynomialFun P p)
    fun p hp ↦ (fderiv_polynomialFun_ne_zero_iff P p).mpr (hP p hp)

/-- **Nonsingular affine plane curves are complex manifolds.** If at every point of the curve
`P (z, w) = 0` one of the partial derivatives of the polynomial `P` does not vanish, then the curve
is an analytic manifold modelled on `ℂ` with the charts of `polynomialChartedSpace P hP`. -/
theorem isManifold_polynomial :
    letI := polynomialChartedSpace P hP; IsManifold 𝓘(ℂ) ω (ZeroSet (polynomialFun P)) :=
  isManifold _ _

end Polynomial

end ComplexPlaneCurve
