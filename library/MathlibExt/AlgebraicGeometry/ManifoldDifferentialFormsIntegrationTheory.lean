/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoordinateFormIntegrals
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Integration of top forms on a complex manifold

On a manifold smooth over both `ℝ` and `ℂ`, assume the chart exterior derivative satisfies
`ExteriorTheory`. For a standard real coordinate map and a finite smooth partition of unity
compactly supported in its charts, the chart densities are integrable and their integral is linear
and vanishes on exact forms.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*
  (2nd ed., Ch. 16, Thm. 16.11)][lee2012] (not read; unverified).
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.ManifoldDifferentialFormsWanted

open MathlibExt.AlgebraicGeometry
open ManifoldDifferentialForms KahlerClassGeometry CoordinateFormIntegrals
open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

section

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
local notation "E" => Coordinates n
local notation "𝕀" => 𝓘(ℝ, E)
local notation "χ" => chartAt E (M := M)
local notation "ω" => chartForm ℝ E M

local notation "τ(" a "," b ")" =>
  OpenPartialHomeomorph.trans (OpenPartialHomeomorph.symm (χ a)) (χ b)

private lemma domain_eq (a : M) : chartDomain ℝ E M ⊤ a = (χ a).target := by
  simp [chartDomain, mfld_simps]

private lemma in_chart {p : ℕ} (α : Forms n M p) {a : M} {z : E} (hz : z ∈ (χ a).target) :
    ω α.val a z = (α.val ⟨(χ a).symm z, trivial⟩).compContinuousLinearMap
      (mfderiv 𝕀 𝕀 (χ a).symm z) := by
  have h : z ∈ chartDomain ℝ E M ⊤ a := (domain_eq (n := n) a).symm ▸ hz
  simp only [chartForm, dite_eq_left h]
  rfl

private lemma out_chart {p : ℕ} (α : Forms n M p) {a : M} {z : E} (hz : z ∉ (χ a).target) :
    ω α.val a z = 0 := by
  simp [chartForm, domain_eq, hz]

private lemma smooth_chart {p : ℕ} (α : Forms n M p) (a : M) :
    ContDiffOn ℝ ∞ (ω α.val a) (χ a).target := domain_eq (n := n) a ▸ α.property a

-- Vanishing off a set is enough; no separation assumption on the manifold is needed.
private def Supported {p : ℕ} (α : Forms n M p) (K : Set M) : Prop :=
  ∀ x ∉ K, α.val ⟨x, trivial⟩ = 0

private lemma chart_off {p : ℕ} {α : Forms n M p} {K : Set M} (h : Supported α K)
    (a : M) {z : E} (hz : z ∉ (χ a) '' K) : ω α.val a z = 0 := by
  by_cases ht : z ∈ (χ a).target
  · rw [in_chart _ ht, h _ (fun hk ↦ hz ⟨_, hk, (χ a).right_inv ht⟩)]
    rfl
  · exact out_chart α ht

private lemma chart_compact {p : ℕ} {α : Forms n M p} {K : Set M} (h : Supported α K)
    (hc : IsCompact K) {a : M} (ha : K ⊆ (χ a).source) :
    ContDiff ℝ ∞ (ω α.val a) ∧ HasCompactSupport (ω α.val a) := by
  have hK := hc.image_of_continuousOn ((χ a).continuousOn.mono ha)
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ (χ a).target
    · exact ((smooth_chart α a) z hz).contDiffAt ((χ a).open_target.mem_nhds hz)
    · have hn : z ∉ (χ a) '' K := fun ⟨x, hx, he⟩ ↦ hz (he ▸ (χ a).map_source (ha hx))
      apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hn] with y hy using chart_off h a hy
  · apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    exact fun z hz ↦ by_contra fun hn ↦ hz (chart_off h a hn)

private lemma cast_supported {p q : ℕ} (h : p = q) {α : Forms n M p} {K : Set M}
    (hk : Supported α K) : Supported (castForm n M h α) K := by subst q; exact hk

private lemma chart_cast {p q : ℕ} (h : p = q) (α : Forms n M p) (a : M) (z : E) (v : Fin q → E) :
    ω (castForm n M h α).val a z v = ω α.val a z (v ∘ Fin.cast h) := by subst q; rfl

private lemma cast_linear_apply {p q : ℕ} (h : p = q) (α : Forms n M p) :
    castFormLinear n M h α = castForm n M h α := by subst q; rfl

-- Integration by parts against the constant function has no boundary term.
private lemma compact_extDeriv_integral (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {p : ℕ} {u : E → E [⋀^Fin p]→L[ℝ] ℝ} (hs : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (v : Fin (p + 1) → E) : (∫ z, extDeriv u z v ∂μ) = 0 := by
  let f (i : Fin (p + 1)) (z : E) := u z (i.removeNth v)
  have hf i : ContDiff ℝ ∞ (f i) :=
    (ContinuousAlternatingMap.apply ℝ E ℝ (i.removeNth v)).contDiff.comp hs
  have hk i : HasCompactSupport (f i) :=
    hc.comp_left (g := ContinuousAlternatingMap.apply ℝ E ℝ (i.removeNth v)) (map_zero _)
  have hd i : Integrable (fun z ↦ fderiv ℝ (f i) z (v i)) μ :=
    (((hf i).continuous_fderiv (by simp)).clm_apply continuous_const)
      |>.integrable_of_hasCompactSupport ((hk i).fderiv_apply ℝ (v i))
  have hzero i : (∫ z, fderiv ℝ (f i) z (v i) ∂μ) = 0 := by
    simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (v := v i)
      (f := fun _ ↦ (1 : ℝ)) (g := f i) (by simp) (by simpa using hd i)
      (by simpa using (hf i).continuous.integrable_of_hasCompactSupport (hk i))
      (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ (hf i).differentiable (by simp) _)
  have he (z : E) : extDeriv u z v = ∑ i, (-1 : ℝ) ^ i.val * fderiv ℝ (f i) z (v i) := by
    simp only [extDeriv_apply (hs.differentiable (by simp) z), zsmul_eq_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, f]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ ↦ (hd i).const_mul _)]
  simp [integral_const_mul, hzero]

private abbrev coordMeasure (C : RealCoordinateMap n) : Measure E := Measure.map C.map volume

private def coeff (α : Forms n M (n * 2)) (a : M) (z : E) := ω α.val a z (standardRealFrame n)

private lemma coeff_integrable (C : RealCoordinateMap n) {α : Forms n M (n * 2)} {K : Set M}
    (h : Supported α K) (hc : IsCompact K) {a : M} (ha : K ⊆ (χ a).source) :
    Integrable (coeff α a) (coordMeasure C) := by
  obtain ⟨hs, hk⟩ := chart_compact h hc ha
  let L := ContinuousAlternatingMap.apply ℝ E ℝ (standardRealFrame n)
  exact (L.continuous.comp hs.continuous).integrable_of_hasCompactSupport (hk.comp_left L.map_zero)

private lemma coeff_off_overlap {α : Forms n M (n * 2)} {a b : M}
    (hb : Supported α (χ b).source) {z : E} (hz : z ∉ τ(a,b).source) : coeff α a z = 0 := by
  unfold coeff
  by_cases ht : z ∈ (χ a).target
  · rw [in_chart _ ht, hb ((χ a).symm z) (fun h ↦ hz ⟨ht, h⟩)]
    rfl
  · rw [out_chart _ ht]
    rfl

private lemma frame_change (C : RealCoordinateMap n) (t : E [⋀^Fin (n * 2)]→L[ℝ] ℝ)
    (L : E →L[ℝ] E) :
    t (L ∘ standardRealFrame n) = L.det * t (standardRealFrame n) := by
  let b := (EuclideanSpace.basisFun (Fin (n * 2)) ℝ).toBasis.map C.map.toLinearEquiv
  have hb : ⇑b = standardRealFrame n := funext fun j ↦ by
    simpa [b, EuclideanSpace.basisFun_apply] using C.basis j
  rw [← hb]
  change t.toAlternatingMap (L.toLinearMap ∘ b) = _
  conv_lhs => rw [t.toAlternatingMap.eq_smul_basis_det b]
  simp only [smul_apply, Module.Basis.det_comp, Module.Basis.det_self, mul_one,
    smul_eq_mul]
  exact mul_comm _ _

private lemma smooth_change (k : Type) [NontriviallyNormedField k] [NormedSpace k E]
    [IsManifold 𝓘(k, E) ∞ M] {a b : M} {z : E} (hz : z ∈ τ(a,b).source) :
    ContDiffAt k ∞ τ(a,b) z := by
  have ha := (contMDiffOn_chart_symm (I := 𝓘(k, E)) (n := ∞) (x := a)).contMDiffAt
    ((χ a).open_target.mem_nhds hz.1)
  have hb := (contMDiffOn_chart (I := 𝓘(k, E)) (n := ∞) (x := b)).contMDiffAt
    ((χ b).open_source.mem_nhds hz.2)
  exact (hb.comp z ha).contDiffAt

private lemma det_nonneg [IsManifold 𝓘(ℂ, Coordinates n) ∞ M] {a b : M} {z : E}
    (hz : z ∈ τ(a,b).source) :
    0 ≤ (fderiv ℝ τ(a,b) z).det := by
  have h := ((smooth_change ℂ hz).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  rw [h.fderiv]
  change 0 ≤ ((fderiv ℂ τ(a,b) z).toLinearMap.restrictScalars ℝ).det
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  exact Complex.normSq_nonneg _

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]

private lemma smooth_scalar {w : M → ℝ} (hw : ContMDiff 𝕀 𝓘(ℝ, ℝ) ∞ w) (a : M) :
    ContDiffOn ℝ ∞ (fun z ↦ w ((χ a).symm z)) (χ a).target :=
  (hw.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝕀))).contDiffOn

private def cut {p : ℕ} (A : IntegrationAtlas n M) (i : Fin A.count) (α : Forms n M p) :
    Forms n M p :=
  ⟨fun x ↦ A.weight i x.val • α.val x, fun a ↦ by
    rw [domain_eq]
    apply ((smooth_scalar (A.smooth i) a).smul (smooth_chart α a)).congr
    intro z hz
    have h : z ∈ chartDomain ℝ E M ⊤ a := (domain_eq (n := n) a).symm ▸ hz
    change ω _ a z = A.weight i ((χ a).symm z) • ω α.val a z
    ext v
    simp only [chartForm, dite_eq_left h]
    rfl⟩

private lemma chart_cut {p : ℕ} (A : IntegrationAtlas n M) (i : Fin A.count)
    (α : Forms n M p) (a : M) (z : E) :
    ω (cut A i α).val a z = A.weight i ((χ a).symm z) • ω α.val a z := by
  by_cases hz : z ∈ (χ a).target
  · rw [in_chart _ hz, in_chart _ hz]
    rfl
  · rw [out_chart _ hz, out_chart _ hz, smul_zero]

private lemma sum_cut {p : ℕ} (A : IntegrationAtlas n M) (α : Forms n M p) :
    ∑ i, cut A i α = α := by
  apply Subtype.ext
  funext x
  change (∑ i, cut A i α : smoothForms ℝ E M ⊤ p).val x = _
  rw [Submodule.coe_sum, Finset.sum_apply]
  change ∑ i, A.weight i x.val • α.val x = _
  rw [← Finset.sum_smul, A.sum_one, one_smul]

private lemma cut_supported {p : ℕ} (A : IntegrationAtlas n M) (i : Fin A.count)
    (α : Forms n M p) : Supported (cut A i α) (tsupport (A.weight i)) := by
  intro x hx
  change A.weight i x • α.val _ = 0
  rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]

private lemma cut_supported_of {p : ℕ} (A : IntegrationAtlas n M) (i : Fin A.count)
    {α : Forms n M p} {K : Set M} (h : Supported α K) : Supported (cut A i α) K := by
  intro x hx
  change A.weight i x • α.val _ = 0
  rw [h x hx, smul_zero]

private lemma density_eq (C : RealCoordinateMap n) (A : IntegrationAtlas n M)
    (α : Forms n M (n * 2)) (i : Fin A.count) (z : RealCoordinates n) :
    chartDensity n M C A α i z = coeff (cut A i α) (A.centre i) (C.map z) := by
  rw [coeff, chart_cut]
  rfl

private lemma density_integrable (C : RealCoordinateMap n) (A : IntegrationAtlas n M)
    (α : Forms n M (n * 2)) (i : Fin A.count) : Integrable (chartDensity n M C A α i) := by
  have h := coeff_integrable C (cut_supported A i α) (A.compact i) (a := A.centre i)
    (by simpa only [tsupport, extChartAt_source] using A.support i)
  rw [funext (density_eq C A α i)]
  exact C.map.toHomeomorph.measurableEmbedding.integrable_map_iff.mp h

private def chartIntegralMap (C : RealCoordinateMap n) (A : IntegrationAtlas n M) :
    Forms n M (n * 2) →ₗ[ℝ] ℝ where
  toFun := integral n M C A
  map_add' α β := by
    unfold CoordinateFormIntegrals.integral
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    convert integral_add (density_integrable C A α i) (density_integrable C A β i) using 1
    congr 1
    funext z
    simp [chartDensity, chartForm_add, mul_add]
  map_smul' c α := by
    change ∑ i, _ = c * ∑ i, _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← integral_const_mul]
    congr 1
    funext z
    simp [chartDensity, chartForm_smul, mul_left_comm]

private lemma deriv_change {a b : M} {z : E} (hz : z ∈ τ(a,b).source) :
    fderiv ℝ τ(a,b) z = mfderiv 𝕀 𝕀 (χ b) ((χ a).symm z) ∘L mfderiv 𝕀 𝕀 (χ a).symm z := by
  have ha := (contMDiffOn_chart_symm (I := 𝕀) (n := ∞) (x := a)).contMDiffAt
    ((χ a).open_target.mem_nhds hz.1)
  have hb := (contMDiffOn_chart (I := 𝕀) (n := ∞) (x := b)).contMDiffAt
    ((χ b).open_source.mem_nhds hz.2)
  let f : E → E := (χ b) ∘ (χ a).symm
  calc
    _ = mfderiv 𝕀 𝕀 f z := by rw [mfderiv_eq_fderiv]; rfl
    _ = _ := mfderiv_comp z (hb.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp))

private lemma inverse_chart_deriv {b : M} {x : M} (hx : x ∈ (χ b).source) :
    mfderiv 𝕀 𝕀 (χ b).symm (χ b x) ∘L mfderiv 𝕀 𝕀 (χ b) x = ContinuousLinearMap.id ℝ E := by
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝕀) (x := b)
    (y := x) (by simpa only [extChartAt_source] using hx)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  exact h

private lemma chart_change {p : ℕ} (α : Forms n M p) {a b : M} {z : E}
    (hz : z ∈ τ(a,b).source) : ω α.val a z = (ω α.val b (τ(a,b) z)).compContinuousLinearMap
      (fderiv ℝ τ(a,b) z) := by
  let x := (χ a).symm z
  have ha : z ∈ (χ a).target := hz.1
  have hb : x ∈ (χ b).source := hz.2
  change ω α.val a z = (ω α.val b (χ b x)).compContinuousLinearMap (fderiv ℝ τ(a,b) z)
  rw [in_chart α ha, in_chart α ((χ b).map_source hb), deriv_change hz]
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change α.val ⟨x, trivial⟩ _ = α.val ⟨(χ b).symm (χ b x), trivial⟩ _
  rw [(χ b).left_inv hb]
  congr 1
  funext j
  exact (DFunLike.congr_fun (inverse_chart_deriv hb) (mfderiv 𝕀 𝕀 (χ a).symm z (v j))).symm

section

variable [ExteriorTheory ℝ (Coordinates n) M]

private lemma deriv_in_own_chart {p : ℕ} (α : Forms n M p) (x : M) :
    ω (d ℝ E M p α).val x (χ x x) = extDeriv (ω α.val x) (χ x x) := by
  have hx := mem_chart_source E x
  rw [in_chart _ ((χ x).map_source hx)]
  change ((exteriorDerivative ℝ E M α.val ⟨(χ x).symm (χ x x), trivial⟩).compContinuousLinearMap
    (mfderiv 𝕀 𝕀 (χ x).symm (χ x x))) = _
  rw [(χ x).left_inv hx]
  have hi := mfderivWithin_range_extChartAt_symm (I := 𝕀) (x := x)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hi
  change mfderiv 𝕀 𝕀 (χ x).symm (χ x x) = ContinuousLinearMap.id ℝ E at hi
  rw [hi]
  simp only [exteriorDerivative, mfderiv_extChartAt_self, domain_eq]
  exact congrArg ContinuousAlternatingMap.alternatizeUncurryFin
    (fderivWithin_of_mem_nhds (𝕜 := ℝ) (f := ω α.val x)
      ((χ x).open_target.mem_nhds ((χ x).map_source hx)))

-- The transition to the chart at the point identifies the two exterior derivatives.
private lemma chart_d {p : ℕ} (α : Forms n M p) {a : M} {z : E} (ha : z ∈ (χ a).target) :
    ω (d ℝ E M p α).val a z = extDeriv (ω α.val a) z := by
  let x := (χ a).symm z
  have h : z ∈ τ(a,x).source := ⟨ha, mem_chart_source E x⟩
  have he : ω α.val a =ᶠ[𝓝 z] fun t ↦ (ω α.val x (τ(a,x) t)).compContinuousLinearMap
      (fderiv ℝ τ(a,x) t) := by
    filter_upwards [τ(a,x).open_source.mem_nhds h] with t ht using chart_change α ht
  rw [he.extDeriv_eq, extDeriv_pullback (r := ∞)]
  · exact (chart_change (d ℝ E M p α) h).trans
      (congrArg (·.compContinuousLinearMap (fderiv ℝ τ(a,x) z)) (deriv_in_own_chart α x))
  · exact ((smooth_chart α x).contDiffAt ((χ x).open_target.mem_nhds
      ((χ x).map_source (mem_chart_source E x)))).differentiableAt (by simp)
  · exact smooth_change ℝ h
  · simp

private lemma d_supported {p : ℕ} {α : Forms n M p} {K : Set M} (h : Supported α K)
    (hc : IsClosed K) : Supported (d ℝ E M p α) K := by
  intro x hx
  have hs := mem_chart_source E x
  have ht := (χ x).map_source hs
  have hn : (χ x).symm ⁻¹' Kᶜ ∈ 𝓝 (χ x x) :=
    ((χ x).continuousAt_symm ht).preimage_mem_nhds (hc.isOpen_compl.mem_nhds
      (by simpa only [(χ x).left_inv hs, mem_compl_iff] using hx))
  have he : ω α.val x =ᶠ[𝓝 (χ x x)] 0 := by
    filter_upwards [hn, (χ x).open_target.mem_nhds ht] with y hy hyt
    rw [in_chart α hyt, h _ hy]
    rfl
  change (extDerivWithin (ω α.val x) (chartDomain ℝ E M ⊤ x) (χ x x)).compContinuousLinearMap
    (mfderiv 𝕀 𝕀 (χ x) x) = 0
  rw [domain_eq, extDerivWithin, fderivWithin_of_mem_nhds ((χ x).open_target.mem_nhds ht),
    he.fderiv_eq]
  have hu : ContinuousAlternatingMap.alternatizeUncurryFin (0 : E →L[ℝ] E [⋀^Fin p]→L[ℝ] ℝ) = 0 :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).map_zero
  rw [fderiv_zero]
  exact congrArg (fun t : E [⋀^Fin (p + 1)]→L[ℝ] ℝ ↦
    t.compContinuousLinearMap (mfderiv 𝕀 𝕀 (χ x) x)) hu

end

variable [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]

private lemma integral_overlap (C : RealCoordinateMap n) (α : Forms n M (n * 2)) {a b : M}
    (ha : Supported α (χ a).source) (hb : Supported α (χ b).source) :
    ∫ z, coeff α a z ∂(coordMeasure C) = ∫ z, coeff α b z ∂(coordMeasure C) := by
  let μ := coordMeasure C
  calc
    _ = ∫ z in τ(a,b).source, coeff α a z ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hz ↦ coeff_off_overlap hb hz).symm
    _ = ∫ z in τ(a,b).source, |(fderiv ℝ τ(a,b) z).det| • coeff α b (τ(a,b) z) ∂μ := by
      apply setIntegral_congr_fun τ(a,b).open_source.measurableSet
      intro z hz
      change coeff α a z = |(fderiv ℝ τ(a,b) z).det| * coeff α b (τ(a,b) z)
      rw [abs_of_nonneg (det_nonneg hz)]
      unfold coeff
      rw [chart_change α hz, ContinuousAlternatingMap.compContinuousLinearMap_apply, frame_change C]
    _ = ∫ z in τ(a,b).target, coeff α b z ∂μ :=
      (integral_target_eq_integral_abs_det_fderiv_smul μ (fun _ hz ↦
        ((smooth_change ℝ hz).differentiableAt (by simp)).hasFDerivAt) _).symm
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hz ↦ coeff_off_overlap ha hz

private lemma integral_one_chart (C : RealCoordinateMap n) (A : IntegrationAtlas n M)
    {α : Forms n M (n * 2)} {K : Set M} (h : Supported α K) (hc : IsCompact K)
    {a : M} (ha : K ⊆ (χ a).source) : integral n M C A α = ∫ z, coeff α a z ∂(coordMeasure C) := by
  let μ := coordMeasure C
  calc
    _ = ∑ i, ∫ z, coeff (cut A i α) (A.centre i) z ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [density_eq C A α i]
      exact (C.map.toHomeomorph.measurableEmbedding.integral_map _).symm
    _ = ∑ i, ∫ z, coeff (cut A i α) a z ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      have hi : tsupport (A.weight i) ⊆ (χ (A.centre i)).source := by
        simpa only [tsupport, extChartAt_source] using A.support i
      exact integral_overlap C _ (fun x hx ↦ cut_supported A i α x (mt (fun h ↦ hi h) hx))
        (fun x hx ↦ cut_supported_of A i h x (mt (fun h ↦ ha h) hx))
    _ = ∫ z, ∑ i, coeff (cut A i α) a z ∂μ :=
      (integral_finsetSum _ (fun i _ ↦ coeff_integrable C (cut_supported_of A i h) hc ha)).symm
    _ = _ := by
      congr 1
      funext z
      simp only [coeff, chart_cut, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        ← Finset.sum_mul, A.sum_one, one_mul]

variable [ExteriorTheory ℝ (Coordinates n) M]

private lemma compact_stokes (C : RealCoordinateMap n) (A : IntegrationAtlas n M)
    {p : ℕ} (hp : p + 1 = n * 2) (α : Forms n M p) {K : Set M} (hk : Supported α K)
    (hc : IsCompact K) (hs : IsClosed K) {a : M} (ha : K ⊆ (χ a).source) :
    integral n M C A (castForm n M hp (d ℝ E M p α)) = 0 := by
  rw [integral_one_chart C A (cast_supported hp (d_supported hk hs)) hc ha]
  obtain ⟨hu, hcu⟩ := chart_compact hk hc ha
  let v := standardRealFrame n ∘ Fin.cast hp
  convert compact_extDeriv_integral (coordMeasure C) hu hcu v using 1
  congr 1
  funext z
  rw [coeff, chart_cast]
  by_cases hz : z ∈ (χ a).target
  · rw [chart_d _ hz]
  · rw [out_chart _ hz]
    have ht : z ∉ (χ a) '' K := fun ⟨x, hx, he⟩ ↦ hz (he ▸ (χ a).map_source (ha hx))
    have hK := hc.image_of_continuousOn ((χ a).continuousOn.mono ha)
    have he : ω α.val a =ᶠ[𝓝 z] 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds ht] with y hy using chart_off hk a hy
    rw [he.extDeriv_eq]
    simp [extDeriv, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]

private lemma stokes_partition (C : RealCoordinateMap n) (A : IntegrationAtlas n M)
    (p : ℕ) (h : p + 1 = n * 2) (α : Forms n M p) :
    integral n M C A (castForm n M h (d ℝ E M p α)) = 0 := by
  let L := (chartIntegralMap C A).comp ((castFormLinear n M h).comp (d ℝ E M p))
  have hL (β : Forms n M p) : L β = integral n M C A (castForm n M h (d ℝ E M p β)) :=
    congrArg (integral n M C A) (cast_linear_apply h _)
  rw [← hL, ← sum_cut A α, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [hL]
  exact compact_stokes C A h _ (cut_supported A i α) (A.compact i) isClosed_closure
    (a := A.centre i) (by simpa only [tsupport, extChartAt_source] using A.support i)

end

/-- **Linearity and Stokes' theorem for the chart integral of top forms.** Let $M$ be a manifold
modelled on $\mathbb{C}^n$ that is smooth both as a real and as a complex manifold, assuming the
basic laws of the chart exterior derivative (`ExteriorTheory`); let $C$ identify $\mathbb{R}^{2n}$
with $\mathbb{C}^n$ along the standard real frame, and $A$ be a finite smooth partition of unity
whose weights are nonnegative, with compact supports inside the charts at their centres. Then for
the integral of a smooth $2n$-form, the sum over $A$ of the Lebesgue integrals of its weighted
chart densities, every chart density is integrable, the integral is $\mathbb{R}$-linear, and it
vanishes on $d\beta$ for every smooth $(2n-1)$-form $\beta$ (`IntegrationTheory n M C A`). -/
public theorem integrationTheory (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
    [IsManifold 𝓘(ℂ, Coordinates n) ∞ M] [ExteriorTheory ℝ (Coordinates n) M]
    (C : RealCoordinateMap n) (A : IntegrationAtlas n M) :
    IntegrationTheory n M C A where
  integrable := density_integrable C A
  add := (chartIntegralMap C A).map_add
  smul := (chartIntegralMap C A).map_smul
  stokes := stokes_partition C A

end WantedExt.AlgebraicGeometry.ManifoldDifferentialFormsWanted
