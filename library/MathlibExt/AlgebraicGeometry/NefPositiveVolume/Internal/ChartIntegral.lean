/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.SubsolutionOps
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Integrals of top forms supported in one chart

The integral of a top form which vanishes outside of a compact subset of the source of a chart is
the integral of its density in this chart (`topIntegral_chart`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open Complex Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M]

-- The measure on `ℂⁿ` which is the image of Lebesgue measure on `ℝ²ⁿ` under a real coordinate map.
def chartMeasure (R : RealCoordinateMap n) : Measure (En n) := Measure.map R.map volume

instance instIsAddHaarMeasureChartMeasure (R : RealCoordinateMap n) :
    (chartMeasure R).IsAddHaarMeasure :=
  R.map.isAddHaarMeasure_map volume

private theorem integral_chartMeasure (R : RealCoordinateMap n) (g : En n → ℝ) :
    ∫ y, g y ∂(chartMeasure R) = ∫ z : RealCoordinates n, g (R.map z) :=
  R.map.toHomeomorph.measurableEmbedding.integral_map g

omit [WedgeTheory n M] [ExteriorTheory ℝ (En n) M] in
private theorem chartTopDensity_change (R : RealCoordinateMap n) {p : ℕ} (h : p = n * 2)
    (α : Forms n M p) {a b : M} {y : En n} (hy : y ∈ (realChart n a).target)
    (hb : (realChart n a).symm y ∈ (realChart n b).source) :
    chartTopDensity h α a y =
      Complex.normSq (linMat (fderiv ℂ (fun y ↦ realChart n b ((realChart n a).symm y)) y)).det *
        chartTopDensity h α b (realChart n b ((realChart n a).symm y)) := by
  set w := realChart n b ((realChart n a).symm y) with hw
  have hwt : w ∈ (realChart n b).target := (realChart n b).map_source hb
  have hwb : (realChart n b).symm w = (realChart n a).symm y := (realChart n b).left_inv hb
  rw [chartTopDensity, chart_top R h α hy, chartTopDensity, chart_top R h α hwt, hwb, ← mul_assoc,
    ← map_mul, ← Matrix.det_mul]
  congr 2
  have h1 := (transition_contDiffAt (n := n) hy hb).differentiableAt (by simp)
  have h2 := (transition_contDiffAt (n := n) (a := b) (b := (realChart n a).symm y) hwt
    (by rw [hwb]; exact mem_extChartAt_source _)).differentiableAt (by simp)
  have h3 : chartTransition a y = (fderiv ℂ
    (fun z ↦ realChart n ((realChart n a).symm y) ((realChart n b).symm z)) w).comp
      (fderiv ℂ (fun y ↦ realChart n b ((realChart n a).symm y)) y) := by
    rw [← fderiv_comp y (g := fun z ↦ realChart n ((realChart n a).symm y) ((realChart n b).symm z))
      h2 h1]
    refine Filter.EventuallyEq.fderiv_eq ?_
    have hc : ContinuousAt (realChart n a).symm y := continuousAt_extChartAt_symm'' hy
    filter_upwards [hc.preimage_mem_nhds ((isOpen_extChartAt_source b).mem_nhds hb)] with z hz
    simp only [Function.comp]; rw [(realChart n b).left_inv hz]
  have h4 : chartTransition b w = fderiv ℂ
    (fun z ↦ realChart n ((realChart n a).symm y) ((realChart n b).symm z)) w := by
    rw [chartTransition, hwb]
  rw [h3, linMat_comp, h4, Matrix.det_mul, Matrix.det_mul, mul_comm]

omit [WedgeTheory n M] [ExteriorTheory ℝ (En n) M] in
theorem topIntegral_chart (R : RealCoordinateMap n) (A : IntegrationAtlas n M) {p : ℕ}
    (h : p = n * 2) (α : Forms n M p) {a : M} {S : Set M} (hS : IsCompact S)
    (hSa : S ⊆ (realChart n a).source) (hα : ∀ x ∉ S, topDensity h α x = 0) :
    topIntegral R A h α = ∫ y, chartTopDensity h α a y ∂(chartMeasure R) := by
  subst h
  set ν := chartMeasure R with hν
  let c : Fin A.count → M := A.centre
  have hzero : ∀ (b : M) (y : En n), y ∉ (realChart n b).target → chartTopDensity rfl α b y = 0 :=
    fun b y hy ↦ by
    have hy' : y ∉ chartDomain ℝ (En n) M ⊤ b := by rwa [realChart_domain]
    simp only [chartTopDensity, chartForm, dite_eq_right hy']
    rfl
  have hzero2 : ∀ (b : M) (y : En n), y ∈ (realChart n b).target → (realChart n b).symm y ∉ S →
      chartTopDensity rfl α b y = 0 := fun b y hy hyS ↦
    (chart_top R rfl α hy).trans (mul_eq_zero_of_right _ (hα _ hyS))
  let T : Fin A.count → En n → ℝ := fun i y ↦
    A.weight i ((realChart n (c i)).symm y) * chartTopDensity rfl α (c i) y
  let W : Fin A.count → En n → ℝ := fun i y ↦
    A.weight i ((realChart n a).symm y) * chartTopDensity rfl α a y
  -- the density in the chart at `a` is continuous with compact support
  have hKc : IsCompact (realChart n a '' S) := hS.image_of_continuousOn
    ((continuousOn_extChartAt a).mono hSa)
  have hWoff : ∀ y ∉ realChart n a '' S, chartTopDensity rfl α a y = 0 := fun y hy ↦ by
    by_cases hyt : y ∈ (realChart n a).target
    · exact hzero2 a y hyt fun hs ↦ hy ⟨_, hs, (realChart n a).right_inv hyt⟩
    · exact hzero a y hyt
  have hWc : ∀ i, Continuous (W i) := fun i ↦ by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ (realChart n a).target
    · have h1 : ContinuousAt (fun y ↦ A.weight i ((realChart n a).symm y)) y :=
        (Smooth.inChart_contDiffAt (v := A.weight i) (A.smooth i) hy).continuousAt
      have h2 : ContinuousAt (fun y ↦ chartTopDensity rfl α a y) y :=
        (ContinuousAlternatingMap.apply ℝ (En n) ℝ (topFrame rfl)).continuous.continuousAt.comp
          (chartForm_contDiffAt α hy).continuousAt
      exact h1.mul h2
    · have h1 : y ∉ realChart n a '' S := fun ⟨x, hx, hxy⟩ ↦
        hy (hxy ▸ (realChart n a).map_source (hSa hx))
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds h1] with z hz
      simp only [W]; rw [hWoff z hz, mul_zero]
  have hWs : ∀ i, HasCompactSupport (W i) := fun i ↦ by
    refine HasCompactSupport.of_support_subset_isCompact hKc fun y hy ↦ ?_
    by_contra hy2
    exact hy (by simp only [W]; rw [hWoff y hy2, mul_zero])
  have hWi : ∀ i, Integrable (W i) ν := fun i ↦ (hWc i).integrable_of_hasCompactSupport (hWs i)
  have key : ∀ i, ∫ y, T i y ∂ν = ∫ y, W i y ∂ν := by
    intro i
    let τ : En n → En n := fun y ↦ realChart n (c i) ((realChart n a).symm y)
    let U : Set (En n) := (realChart n a).target ∩ (realChart n a).symm ⁻¹'
      (realChart n (c i)).source
    have hUo : IsOpen U := (continuousOn_extChartAt_symm a).isOpen_inter_preimage
      (isOpen_extChartAt_target a)
      (isOpen_extChartAt_source (c i))
    have hinj : InjOn τ U := fun y hy z hz hyz ↦ by
      have h1 := (realChart n (c i)).injOn hy.2 hz.2 hyz
      exact (realChart n a).symm.injOn hy.1 hz.1 h1
    have hder : ∀ y ∈ U, HasFDerivWithinAt τ ((fderiv ℂ τ y).restrictScalars ℝ) U y :=
      fun y hy ↦ (((transition_contDiffAt (n := n) hy.1 hy.2).differentiableAt
        (by simp)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    have h1 : ∫ y, T i y ∂ν = ∫ y in τ '' U, T i y ∂ν := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
      by_cases hyt : y ∈ (realChart n (c i)).target
      · have h2 : (realChart n (c i)).symm y ∉ S :=
          fun hs ↦ hy ⟨realChart n a ((realChart n (c i)).symm y),
          ⟨(realChart n a).map_source (hSa hs), by
            rw [mem_preimage, (realChart n a).left_inv (hSa hs)]; exact
              (realChart n (c i)).map_target hyt⟩, by
          simp only [τ]; rw [(realChart n a).left_inv (hSa hs), (realChart n (c i)).right_inv hyt]⟩
        simp only [T]; rw [hzero2 (c i) y hyt h2, mul_zero]
      · simp only [T]; rw [hzero (c i) y hyt, mul_zero]
    have h2 : ∫ y, W i y ∂ν = ∫ y in U, W i y ∂ν := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
      by_cases hyt : y ∈ (realChart n a).target
      · have h3 : A.weight i ((realChart n a).symm y) = 0 := by
          by_contra hne
          exact hy ⟨hyt, A.support i (subset_closure hne)⟩
        simp only [W]; rw [h3, zero_mul]
      · simp only [W]; rw [hzero a y hyt, mul_zero]
    rw [h1, h2, integral_image_eq_integral_abs_det_fderiv_smul ν hUo.measurableSet hder hinj]
    refine setIntegral_congr_fun hUo.measurableSet fun y hy ↦ ?_
    have h4 : ((fderiv ℂ τ y).restrictScalars ℝ).det =
      Complex.normSq (linMat (fderiv ℂ τ y)).det := by
      rw [← det_eq_linMat]
      exact det_real_of_complex (fderiv ℂ τ y : En n →ₗ[ℂ] En n)
    simp only [T, W, smul_eq_mul]
    rw [h4, abs_of_nonneg (Complex.normSq_nonneg _), chartTopDensity_change R rfl α hy.1 hy.2]
    have h5 : (realChart n (c i)).symm (τ y) = (realChart n a).symm y :=
      (realChart n (c i)).left_inv hy.2
    rw [h5]; ring
  calc topIntegral R A rfl α = ∑ i, ∫ y, T i y ∂ν := by
        change ∑ i, ∫ z, chartDensity n M R A α i z = _
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_chartMeasure]; rfl
    _ = ∑ i, ∫ y, W i y ∂ν := Finset.sum_congr rfl fun i _ ↦ key i
    _ = ∫ y, ∑ i, W i y ∂ν := (integral_finsetSum _ fun i _ ↦ hWi i).symm
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp only [W]
        rw [← Finset.sum_mul, A.sum_one, one_mul]

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
