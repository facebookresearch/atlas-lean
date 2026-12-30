/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.DdcManifold

/-!
# Integration by parts for `d dᶜ`

The integral of top forms is monotone in the density (`topIntegral_mono`), and in complex dimension
`n = k + 1`, for a closed form `α` of type (1,1) and smooth functions `f` and `g` the integrals of
`f • (α ^ k ∧ d dᶜ g)` and of `g • (α ^ k ∧ d dᶜ f)` agree (`topIntegral_parts`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open Complex Set MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ}

private theorem extDeriv_two_apply {b₁ : En n → En n [⋀^Fin 1]→L[ℝ] ℝ} (z u w : En n) :
    extDeriv b₁ z ![u, w] = fderiv ℝ b₁ z u ![w] - fderiv ℝ b₁ z w ![u] := by
  change (ContinuousAlternatingMap.alternatizeUncurryFin _) _ = _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have h1 : (0 : Fin 2).removeNth ![u, w] = ![w] := by
    funext i; fin_cases i; rfl
  have h2 : (1 : Fin 2).removeNth ![u, w] = ![u] := by
    funext i; fin_cases i; rfl
  rw [h1, h2]
  simp [sub_eq_add_neg]

-- The defect of the product rule used in integration by parts.
private def antiPart (g h : En n → ℝ) (z : En n) : TwoForm n :=
  extDeriv (fun y ↦ g y • dcEuclid h y - h y • dcEuclid g y)
    z - (g z • ddcEuclid h z - h z • ddcEuclid g z)

private theorem antiPart_anti {g h : En n → ℝ} {z : En n} (hg : ContDiffAt ℝ 2 g z)
    (hh : ContDiffAt ℝ 2 h z) (u w : En n) :
    antiPart g h z ![I • u, I • w] = - antiPart g h z ![u, w] := by
  have dg : HasFDerivAt g (fderiv ℝ g z) z := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have dh : HasFDerivAt h (fderiv ℝ h z) z := (hh.differentiableAt (by norm_num)).hasFDerivAt
  have ddh : HasFDerivAt (dcEuclid h) (fderiv ℝ (dcEuclid h) z) z := by
    refine DifferentiableAt.hasFDerivAt ?_
    rw [dcEuclid_eq]
    exact (dcHessian n).differentiableAt.comp _
      ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  have ddg : HasFDerivAt (dcEuclid g) (fderiv ℝ (dcEuclid g) z) z := by
    refine DifferentiableAt.hasFDerivAt ?_
    rw [dcEuclid_eq]
    exact (dcHessian n).differentiableAt.comp _
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  have key : ∀ a b : En n, antiPart g h z ![a, b] =
      - fderiv ℝ g z a * fderiv ℝ h z (I • b) + fderiv ℝ g z b * fderiv ℝ h z (I • a)
      + fderiv ℝ h z a * fderiv ℝ g z (I • b) - fderiv ℝ h z b * fderiv ℝ g z (I • a) := by
    intro a b
    have h1 := ((dg.smul ddh).sub (dh.smul ddg)).fderiv
    have h2 : antiPart g h z ![a, b] =
        extDeriv (fun y ↦ g y • dcEuclid h y - h y • dcEuclid g y) z ![a, b] -
          (g z * ddcEuclid h z ![a, b] - h z * ddcEuclid g z ![a, b]) := rfl
    rw [h2, extDeriv_two_apply]
    have h3 : fderiv ℝ (fun y ↦ g y • dcEuclid h y - h y • dcEuclid g y) z = _ := h1
    rw [h3, ddcEuclid, ddcEuclid, extDeriv_two_apply, extDeriv_two_apply]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, dcEuclid_apply]
    simp only [Matrix.cons_val_zero]
    ring
  rw [key, key, I_smul_I, I_smul_I]
  simp only [map_neg]
  ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M]

-- The product of a smooth function and a smooth global form.
def mulForm (f : M → ℝ) (hf : Smooth n f) {p : ℕ} (α : Forms n M p) : Forms n M p :=
  ⟨fun x ↦ f x.1 • α.val x, by
    intro a
    rw [realChart_domain]
    have h1 : ∀ z ∈ (realChart n a).target,
      chartForm ℝ (En n) M (fun x : (⊤ : TopologicalSpace.Opens M) ↦
        f x.1 • α.val x) a z = inChart n f a z • chartForm ℝ (En n) M α.val a z := by
      intro z hz
      rw [chartForm_eq _ hz, chartForm_eq _ hz]
      rfl
    have h2 : ContDiffOn ℝ ∞ (chartForm ℝ (En n) M α.val a) (realChart n a).target := by
      have := α.property a; rwa [realChart_domain] at this
    exact ((hf.inChart_contDiffOn a).smul h2).congr h1⟩

theorem formAt_mulForm {f : M → ℝ} (hf : Smooth n f) {p : ℕ} (α : Forms n M p) (x : M)
    (v : Fin p → En n) : formAt (mulForm f hf α).val x v = f x * formAt α.val x v := rfl

theorem chart_mulForm {f : M → ℝ} (hf : Smooth n f) {p : ℕ} (α : Forms n M p) {a : M} {z : En n}
    (hz : z ∈ (realChart n a).target) : chartForm ℝ (En n) M (mulForm f hf α).val a z =
      inChart n f a z • chartForm ℝ (En n) M α.val a z := by
  rw [chartForm_eq _ hz, chartForm_eq _ hz]; rfl

theorem chart_top (R : RealCoordinateMap n) {p : ℕ} (h : p = n * 2) (α : Forms n M p) {a : M}
    {z : En n} (hz : z ∈ (realChart n a).target) :
    chartForm ℝ (En n) M α.val a z (topFrame h) =
      Complex.normSq (linMat (chartTransition a z)).det * formAt α.val ((realChart n a).symm z)
        (topFrame h) := by
  rw [chartForm_eq _ hz]
  exact top_pull R h (formAt α.val ((realChart n a).symm z)).toAlternatingMap (chartTransition a z)

variable [ExteriorTheory ℝ (En n) M]

private theorem formAt_d_antisymm {f g : M → ℝ} (hf : Smooth n f) (hg : Smooth n g) (x : M) :
    formAt (d ℝ (En n) M 1 (mulForm f hf (dcForm g hg) - mulForm g hg (dcForm f hf))).val x =
      f x • ddcAt (n := n) g x - g x • ddcAt (n := n) f x +
        antiPart (inChart n f x) (inChart n g x) (realChart n x x) := by
  rw [formAt_d]
  have h1 : chartForm ℝ (En n) M (mulForm f hf (dcForm g hg) - mulForm g hg (dcForm f hf)).val x
      =ᶠ[𝓝 (realChart n x x)] fun y ↦ inChart n f x y • dcEuclid (inChart n g x)
        y - inChart n g x y • dcEuclid (inChart n f x) y := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, En n)) x] with y hy
    rw [← chart_dcForm hg hy, ← chart_dcForm hf hy, ← chart_mulForm hf _ hy,
      ← chart_mulForm hg _ hy,
      chartForm_eq _ hy, chartForm_eq _ hy, chartForm_eq _ hy]
    rfl
  rw [h1.extDeriv_eq, antiPart, ddcAt, ddcAt]
  have h2 : inChart n f x (realChart n x x) = f x := by simp only [inChart, extChartAt_to_inv]
  have h3 : inChart n g x (realChart n x x) = g x := by simp only [inChart, extChartAt_to_inv]
  rw [h2, h3]
  abel

variable [WedgeTheory n M]

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem formAt_wedgePower (α : Forms n M 2) (k : ℕ) (x : M) (v : Fin (2 * k) → En n) :
    formAt (wedgePower n M α k).val x v = powAlt (formAt α.val x).toAlternatingMap k v := by
  induction k with
  | zero => exact formAt_unit x v
  | succ k ih =>
    rw [formAt_wedgePower_succ, powAlt_succ]
    have : (⇑(formAt (wedgePower n M α k).val x) : (Fin (2 * k) → En n) → ℝ) =
        powAlt (formAt α.val x).toAlternatingMap k := by funext w; exact ih w
    rw [this]; rfl

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem formAt_mixedPower_topFrame (k : ℕ) (h : 2 * k + 2 = n * 2) (α β : Forms n M 2) (x : M) :
    formAt (mixedPower k α β).val x (topFrame h) =
      mixedTop k h (formAt α.val x) (formAt β.val x) := by
  rw [formAt_mixedPower, mixedTop_eq]
  have : (⇑(formAt (wedgePower n M α k).val x) : (Fin (2 * k) → En n) → ℝ) =
      powAlt (formAt α.val x).toAlternatingMap k := by funext w; exact formAt_wedgePower α k x w
  rw [this]

variable (R : RealCoordinateMap n) (A : IntegrationAtlas n M) [IntegrationTheory n M R A]

omit [WedgeTheory n M] in
theorem topIntegral_mono {p q : ℕ} (h : p = n * 2) (h' : q = n * 2) (α : Forms n M p)
    (β : Forms n M q) (hαβ : ∀ x, formAt α.val x (topFrame h) ≤ formAt β.val x (topFrame h')) :
    topIntegral R A h α ≤ topIntegral R A h' β := by
  subst h
  subst h'
  rw [topIntegral, topIntegral]
  change integral n M R A α ≤ integral n M R A β
  refine Finset.sum_le_sum fun i _ ↦ integral_mono (IntegrationTheory.integrable α i)
    (IntegrationTheory.integrable β i) fun z ↦ ?_
  simp only [chartDensity]
  refine mul_le_mul_of_nonneg_left ?_ (A.nonnegative _ _)
  by_cases hz : R.map z ∈ (realChart n (A.centre i)).target
  · have h1 := chart_top R rfl α hz
    have h2 := chart_top R rfl β hz
    have h3 : (topFrame (rfl : n * 2 = n * 2)) = standardRealFrame n := rfl
    rw [h3] at h1 h2
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left (hαβ _) (Complex.normSq_nonneg _)
  · have hz' : R.map z ∉ chartDomain ℝ (En n) M ⊤ (A.centre i) := by rwa [realChart_domain]
    simp only [chartForm, dite_eq_right hz']
    exact le_rfl

omit [WedgeTheory n M] in
theorem topIntegral_eq {p q : ℕ} (h : p = n * 2) (h' : q = n * 2) (α : Forms n M p)
    (β : Forms n M q) (hαβ : ∀ x, formAt α.val x (topFrame h) = formAt β.val x (topFrame h')) :
    topIntegral R A h α = topIntegral R A h' β :=
  le_antisymm (topIntegral_mono R A h h' α β fun x ↦ (hαβ x).le)
    (topIntegral_mono R A h' h β α fun x ↦ (hαβ x).ge)

theorem topIntegral_parts {α : Forms n M 2} (hα : d ℝ (En n) M 2 α = 0)
    (hα1 : ∀ x, OneOne (formAt α.val x)) {f g : M → ℝ} (hf : Smooth n f) (hg : Smooth n g) {k : ℕ}
    (h : 2 * k + 2 = n * 2) :
    topIntegral R A h (mulForm f hf (mixedPower k α (ddcForm g hg))) =
      topIntegral R A h (mulForm g hg (mixedPower k α (ddcForm f hf))) := by
  have h1 := topIntegral_mixedPower_exact R A hα
    (mulForm f hf (dcForm g hg) - mulForm g hg (dcForm f hf)) h
  have h2 : topIntegral R A h (mixedPower k α
      (d ℝ (En n) M 1 (mulForm f hf (dcForm g hg) - mulForm g hg (dcForm f hf)))) =
      topIntegral R A h (mulForm f hf (mixedPower k α (ddcForm g hg)) +
        (-1 : ℝ) • mulForm g hg (mixedPower k α (ddcForm f hf))) := by
    refine topIntegral_eq R A h h _ _ fun x ↦ ?_
    rw [formAt_add, formAt_smul, formAt_mulForm, formAt_mulForm, formAt_mixedPower_topFrame,
      formAt_mixedPower_topFrame, formAt_mixedPower_topFrame, formAt_ddcForm,
      formAt_ddcForm, formAt_d_antisymm]
    have h3 : f x • ddcAt (n := n) g x - g x • ddcAt (n := n) f x +
        antiPart (inChart n f x) (inChart n g x) (realChart n x x) = (f x • ddcAt (n := n) g x +
        (-g x) • ddcAt (n := n) f x) + antiPart (inChart n f x) (inChart n g x)
          (realChart n x x) := by
      congr 1
      rw [sub_eq_add_neg]
      congr 1
      ext v; simp
    rw [h3, mixedTop_add, mixedTop_add, mixedTop_smul, mixedTop_smul, mixedTop_anti R k h (hα1 x)
      (antiPart_anti ((hf.inChart_contDiffAt (mem_extChartAt_target x)).of_le (by simp))
        ((hg.inChart_contDiffAt (mem_extChartAt_target x)).of_le (by simp)))]
    ring
  rw [h1, topIntegral_add, topIntegral_smul] at h2
  linarith

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
