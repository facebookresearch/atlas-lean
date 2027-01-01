/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.SmoothingLocal

/-!
# Gluing the mollifications of subsolutions

The mollifications of a function in the charts of a finite cover are glued by a logarithmic sum
(`glueSmooth`). For `χ` positive of type (1,1) and `μ` of positive density, given the two cutoff
derivative bounds, the overlap and local subsolution estimates at tolerance `δ > 0`, and an absolute
bound on the subsolution, `glueSmooth_sub` gives a perturbed Monge–Ampère bound for the glued
function.

The gluing follows the proof of Theorem 2 of Z. Błocki and S. Kołodziej, *On regularization of
plurisubharmonic functions on manifolds*, Proc. Amer. Math. Soc. 135 (2007), with a logarithmic sum
instead of a regularised maximum. The bound on the determinant is not part of that theorem.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open Complex Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ}

private theorem oneOne_sum {ι : Type*} (s : Finset ι) {f : ι → TwoForm n}
    (hf : ∀ i ∈ s, OneOne (f i)) :
    OneOne (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro u v; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun i hi ↦ hf i (by simp [hi]))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]

omit [ExteriorTheory ℝ (En n) M] in
theorem exists_form_bound [CompactSpace M] (χ : Forms n M 2) (hχ : ∀ x, Pos (formAt χ.val x))
    (β : Forms n M 2) (hβ : ∀ x, OneOne (formAt β.val x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, Psd (C • formAt χ.val x + formAt β.val x) ∧
      Psd (C • formAt χ.val x - formAt β.val x) := by
  have key : ∃ C : ℝ, ∀ x : M, ∀ C' : ℝ, C ≤ C' →
      Psd (C' • formAt χ.val x + formAt β.val x) ∧ Psd (C' • formAt χ.val x - formAt β.val x) := by
    refine exists_const_of_locally (P := fun (x : M) (C : ℝ) ↦ ∀ C' : ℝ, C ≤ C' →
      Psd (C' • formAt χ.val x + formAt β.val x) ∧ Psd (C' • formAt χ.val x - formAt β.val x))
      (fun x a b hab h C' hC' ↦ h C' (hab.trans hC')) fun a ↦ ?_
    set X := chartForm ℝ (En n) M χ.val a with hX
    set B := chartForm ℝ (En n) M β.val a with hB
    set z₀ := realChart n a a with hz₀
    have cX : ContinuousAt X z₀ := (chartForm_contDiffAt χ (mem_extChartAt_target a)).continuousAt
    have cB : ContinuousAt B z₀ := (chartForm_contDiffAt β (mem_extChartAt_target a)).continuousAt
    have hX0 : Pos (X z₀) := chart_pos χ hχ (mem_extChartAt_target a)
    set τ := formTrace (X z₀) (stdForm n) + 1 with hτ
    have hτ0 : 0 < τ := by linarith [formTrace_nonneg hX0 stdForm_pos.psd]
    refine ⟨2 * τ * (‖B z₀‖ + 1), ?_⟩
    have e1 : ∀ᶠ z in 𝓝 z₀, ‖X z - X z₀‖ < 1 / (2 * τ) := by
      have := (cX.sub (continuousAt_const (y := X z₀))).norm
      have h1 : Tendsto (fun z ↦ ‖X z - X z₀‖) (𝓝 z₀) (𝓝 0) := by
        simpa using this.tendsto
      exact h1.eventually (gt_mem_nhds (by positivity))
    have e2 : ∀ᶠ z in 𝓝 z₀, ‖B z‖ < ‖B z₀‖ + 1 := cB.norm.eventually (gt_mem_nhds (by linarith))
    have e3 : ∀ᶠ z in 𝓝 z₀, z ∈ (realChart n a).target :=
      extChartAt_target_mem_nhds (I := 𝓘(ℝ, En n)) a
    have hc := continuousAt_extChartAt (I := 𝓘(ℝ, En n)) a
    filter_upwards [hc.eventually e1, hc.eventually e2, hc.eventually e3,
      extChartAt_source_mem_nhds (I := 𝓘(ℝ, En n)) a] with x h1 h2 h3 h4 C' hC'
    set z := realChart n a x with hz
    have hxz : (realChart n a).symm z = x := (realChart n a).left_inv h4
    have hb : ∀ u, (‖B z₀‖ + 1) * ‖u‖ ^ 2 ≤ C' * X z ![u, I • u] := fun u ↦ by
      have k1 := hX0.lower u
      have k2 := (abs_le.mp (abs_two_apply_I_le (X z - X z₀) u)).1
      rw [ContinuousAlternatingMap.sub_apply] at k2
      have k3 := mul_le_mul_of_nonneg_right h1.le (sq_nonneg ‖u‖)
      have k4 : 0 ≤ X z₀ ![u, I • u] := hX0.psd.2 u
      have k5 : ‖u‖ ^ 2 ≤ τ * X z₀ ![u, I • u] := by rw [hτ, add_mul]; linarith
      have k6 : ‖u‖ ^ 2 ≤ 2 * τ * X z ![u, I • u] := by
        have k7 : 2 * τ * (1 / (2 * τ) * ‖u‖ ^ 2) = ‖u‖ ^ 2 := by field_simp
        have k8 : 2 * τ * (X z₀ ![u, I • u] - 1 / (2 * τ) * ‖u‖ ^ 2) ≤ 2 * τ * X z ![u, I • u] :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        rw [mul_sub, k7] at k8
        linarith
      have k9 : 0 ≤ X z ![u, I • u] := by
        have : 0 ≤ 2 * τ * X z ![u, I • u] := (sq_nonneg _).trans k6
        exact nonneg_of_mul_nonneg_right this (by positivity)
      calc _ ≤ (‖B z₀‖ + 1) * (2 * τ * X z ![u, I • u]) :=
            mul_le_mul_of_nonneg_left k6 (by positivity)
        _ = 2 * τ * (‖B z₀‖ + 1) * X z ![u, I • u] := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hC' k9
    have hBu : ∀ u, |B z ![u, I • u]| ≤ C' * X z ![u, I • u] := fun u ↦
      (abs_two_apply_I_le (B z) u).trans
        ((mul_le_mul_of_nonneg_right h2.le (sq_nonneg _)).trans (hb u))
    have hXp : X z = pull (chartTransition a z) (formAt χ.val x) := by
      rw [hX, chartForm_eq _ h3, hxz]; rfl
    have hBp : B z = pull (chartTransition a z) (formAt β.val x) := by
      rw [hB, chartForm_eq _ h3, hxz]; rfl
    have hdet := chartTransition_det (n := n) h3
    constructor
    · refine Psd.of_pull hdet (((hχ x).1.smul _).add (hβ x)) ?_
      have :
          pull (chartTransition a z) (C' • formAt χ.val x + formAt β.val x) = C' • X z + B z := by
        rw [hXp, hBp]; rfl
      rw [this]
      refine ⟨by rw [← this]; exact (((hχ x).1.smul _).add (hβ x)).pull _, fun u ↦ ?_⟩
      rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      linarith [(abs_le.mp (hBu u)).1]
    · refine Psd.of_pull hdet (((hχ x).1.smul _).sub (hβ x)) ?_
      have :
          pull (chartTransition a z) (C' • formAt χ.val x - formAt β.val x) = C' • X z - B z := by
        rw [hXp, hBp]; rfl
      rw [this]
      refine ⟨by rw [← this]; exact (((hχ x).1.smul _).sub (hβ x)).pull _, fun u ↦ ?_⟩
      rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      linarith [(abs_le.mp (hBu u)).2]
  obtain ⟨C, hC⟩ := key
  exact ⟨max C 0, le_max_right _ _, fun x ↦ hC x _ (le_max_left _ _)⟩

theorem exists_ddcAt_bound [CompactSpace M] (χ : Forms n M 2) (hχ : ∀ x, Pos (formAt χ.val x))
    {f : M → ℝ} (hf : Smooth n f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, Psd (C • formAt χ.val x + ddcAt (n := n) f x) ∧
      Psd (C • formAt χ.val x - ddcAt (n := n) f x) := by
  obtain ⟨C, hC, h⟩ := exists_form_bound χ hχ (ddcForm f hf) fun x ↦ by
    rw [formAt_ddcForm]; exact ddcAt_oneOne hf x
  exact ⟨C, hC, fun x ↦ by rw [← formAt_ddcForm hf]; exact h x⟩

variable (𝒞 : ChartCover n M)

-- The sum over `a ∈ t` of `θ a x ^ 2 * exp (w a / δ)`, where `w a` is the mollification of `v` of
-- radius `r` in the chart at `a`, taken at the coordinate of `x`.
def expGlue (δ r : ℝ) (hr : 0 < r) (v : M → ℝ) (x : M) : ℝ :=
  ∑ a ∈ 𝒞.t, 𝒞.θ a x * 𝒞.θ a x * Real.exp (δ⁻¹ * chartMollify 𝒞 r hr v a (realChart n a x))

-- The function `δ * log (expGlue 𝒞 δ r hr v x)`, which glues the mollifications of `v` in the
-- charts of the cover.
def glueSmooth (δ r : ℝ) (hr : 0 < r) (v : M → ℝ) (x : M) : ℝ := δ * Real.log (expGlue 𝒞 δ r hr v x)

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem exp_le_expGlue (δ r : ℝ) (hr : 0 < r) (v : M → ℝ) {x : M} {b : M} (hb : b ∈ 𝒞.t)
    (hbx : 𝒞.θ b x = 1) : Real.exp (δ⁻¹ * chartMollify 𝒞 r hr v b (realChart n b x)) ≤
      expGlue 𝒞 δ r hr v x := by
  have h1 := Finset.single_le_sum (f := fun a ↦
    𝒞.θ a x * 𝒞.θ a x * Real.exp (δ⁻¹ * chartMollify 𝒞 r hr v a (realChart n a x))) (fun a _ ↦
      mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le) hb
  simp only [hbx, one_mul] at h1
  exact h1

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
private theorem expGlue_pos (δ r : ℝ) (hr : 0 < r) (v : M → ℝ) (x : M) :
    0 < expGlue 𝒞 δ r hr v x := by
  obtain ⟨b, hb, hbx⟩ := 𝒞.cover x
  exact (Real.exp_pos _).trans_le (exp_le_expGlue 𝒞 δ r hr v hb hbx)

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem chartMollify_le_glueSmooth {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (v : M → ℝ) {x : M} {b : M}
    (hb : b ∈ 𝒞.t) (hbx : 𝒞.θ b x = 1) : chartMollify 𝒞 r hr v b (realChart n b x) ≤
      glueSmooth 𝒞 δ r hr v x := by
  have h1 := Real.log_le_log (Real.exp_pos _) (exp_le_expGlue 𝒞 δ r hr v hb hbx)
  rw [Real.log_exp] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hδ.le
  rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at h2
  exact h2

omit [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
private theorem expGlue_smooth (δ r : ℝ) (hr : 0 < r) {v : M → ℝ} (hv : Smooth n v) :
    Smooth n (expGlue 𝒞 δ r hr v) := by
  refine contMDiff_finsetSum fun a _ x ↦ ?_
  by_cases hx : x ∈ (realChart n a).source
  · have h1 : ContMDiffAt 𝓘(ℝ, En n) 𝓘(ℝ, En n) ∞ (realChart n a) x :=
      contMDiffAt_extChartAt' (by simpa using hx)
    have h2 :
        ContMDiffAt 𝓘(ℝ, En n) 𝓘(ℝ, ℝ) ∞ (fun x ↦ chartMollify 𝒞 r hr v a (realChart n a x)) x :=
      ((chartMollify_contDiff 𝒞 hr hv a).contMDiff.contMDiffAt).comp x h1
    have h3 : ContMDiffAt 𝓘(ℝ, En n) 𝓘(ℝ, ℝ) ∞
        (fun x ↦ Real.exp (δ⁻¹ * chartMollify 𝒞 r hr v a (realChart n a x))) x :=
      (Real.contDiff_exp.contMDiff.contMDiffAt).comp x (contMDiffAt_const.mul h2)
    exact ((𝒞.smooth a x).mul (𝒞.smooth a x)).mul h3
  · have h1 : x ∉ tsupport (𝒞.θ a) := fun h ↦ hx (𝒞.supp a x h).1
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h1] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy]; simp

omit [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem glueSmooth_smooth (δ r : ℝ) (hr : 0 < r) {v : M → ℝ} (hv : Smooth n v) :
    Smooth n (glueSmooth 𝒞 δ r hr v) := fun x ↦
  contMDiffAt_const.mul (((Real.contDiffAt_log.mpr (expGlue_pos 𝒞 δ r hr v x).ne').contMDiffAt).comp
    x
    (expGlue_smooth 𝒞 δ r hr hv x))

omit [ExteriorTheory ℝ (En n) M] in
theorem glueSmooth_sub (R : RealCoordinateMap n) (χ : Forms n M 2) (hχ : ∀ x, Pos (formAt χ.val x))
    {p : ℕ} (h : p = n * 2) (μ : Forms n M p) (hμ : ∀ x, 0 < topDensity h μ x) {lam : ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hC1 : ∀ a ∈ 𝒞.t, ∀ x, Psd (C • formAt χ.val x + ddcAt (n := n) (𝒞.θ a) x))
    (hC2 : ∀ a ∈ 𝒞.t, ∀ x, Psd (C • formAt χ.val x - ddcAt (n := n) (fun y ↦ 𝒞.θ a y * 𝒞.θ a y) x))
    {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) {v : M → ℝ} (hv : IsSubsolution χ h μ lam v)
    (hcross : ∀ a ∈ 𝒞.t, ∀ x ∈ tsupport (𝒞.θ a), ∀ b ∈ 𝒞.t, x ∈ tsupport (𝒞.θ b) →
      chartMollify 𝒞 r hr v a (realChart n a x) ≤ chartMollify 𝒞 r hr v b (realChart n b x) + δ)
    (hsub : ∀ a ∈ 𝒞.t, ∀ z ∈ Metric.closedBall (realChart n a a) (2 * 𝒞.ρ a),
      ((1 + δ) • chartForm ℝ (En n) M χ.val a z + ddcEuclid (chartMollify 𝒞 r hr v a) z,
        lam * chartMollify 𝒞 r hr v a z + Real.log (chartTopDensity h μ a z) - δ) ∈
        mongeAmpereSet n) {C0 : ℝ} (hv0 : ∀ x, |v x| ≤ C0) (x : M) :
    ∃ P, P ≤ C0 ∧ glueSmooth 𝒞 δ r hr v x ≤ P + δ * (1 + Real.log 𝒞.t.card) ∧
      ((1 + (1 + 5 * 𝒞.t.card * Real.exp 1 * C) * δ) • formAt χ.val x +
          ddcAt (n := n) (glueSmooth 𝒞 δ r hr v) x, lam * P + Real.log (topDensity h μ x) - δ) ∈
        mongeAmpereSet n := by
  classical
  set T := 𝒞.t.filter fun a ↦ x ∈ tsupport (𝒞.θ a) with hT
  have hTt : ∀ a ∈ T, a ∈ 𝒞.t ∧ x ∈ tsupport (𝒞.θ a) := fun a ha ↦ by simpa [hT] using ha
  have hTs : ∀ a ∈ T, x ∈ (realChart n a).source := fun a ha ↦ (𝒞.supp a x (hTt a ha).2).1
  set z₀ := realChart n x x with hz₀
  have hz₀x : (realChart n x).symm z₀ = x := extChartAt_to_inv x
  let g : M → M → ℝ := fun a y ↦ chartMollify 𝒞 r hr v a (realChart n a y)
  let th : M → En n → ℝ := fun a ↦ inChart n (𝒞.θ a) x
  let w : M → En n → ℝ := fun a ↦ inChart n (g a) x
  have hthz : ∀ a, th a z₀ = 𝒞.θ a x := fun a ↦ inChart_self _ _
  have hwz : ∀ a, w a z₀ = g a x := fun a ↦ inChart_self _ _
  have cth : ∀ a, ContDiffAt ℝ ∞ (th a) z₀ :=
    fun a ↦ (𝒞.smooth a).inChart_contDiffAt (mem_extChartAt_target x)
  have cw : ∀ a ∈ T, ContDiffAt ℝ ∞ (w a) z₀ := fun a ha ↦ by
    have h1 := transition_contDiffAt_real (n := n) (a := x) (b := a) (mem_extChartAt_target x) (by
      rw [extChartAt_to_inv]; exact hTs a ha)
    exact ((chartMollify_contDiff 𝒞 hr hv.1 a).contDiffAt).comp z₀ h1
  set F : ℝ := ∑ a ∈ T, th a z₀ * th a z₀ * Real.exp (δ⁻¹ * w a z₀) with hF
  have hFg : F = expGlue 𝒞 δ r hr v x := by
    rw [hF, expGlue]
    simp only [hthz, hwz]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha haT ↦ ?_
    have : x ∉ tsupport (𝒞.θ a) := fun h1 ↦ haT (by simp [hT, ha, h1])
    rw [image_eq_zero_of_notMem_tsupport this]; simp
  have hF0 : 0 < F := by rw [hFg]; exact expGlue_pos 𝒞 δ r hr v x
  obtain ⟨b, hb, hbx⟩ := 𝒞.cover x
  have hbT : b ∈ T := by
    simp only [hT, Finset.mem_filter]
    exact ⟨hb, subset_tsupport _ (by simp [hbx])⟩
  let G : En n → ℝ := fun z ↦ δ * Real.log (∑ a ∈ T, th a z * th a z * Real.exp (δ⁻¹ * w a z))
  have hG : inChart n (glueSmooth 𝒞 δ r hr v) x =ᶠ[𝓝 z₀] G := by
    have h1 : ∀ᶠ y in 𝓝 x, ∀ a ∈ 𝒞.t, a ∉ T → 𝒞.θ a y = 0 := by
      refine (Filter.eventually_all_finset 𝒞.t).mpr fun a ha ↦ ?_
      by_cases haT : a ∈ T
      · exact Eventually.of_forall fun y h2 ↦ absurd haT h2
      · have h3 : x ∉ tsupport (𝒞.θ a) := fun h4 ↦ haT (by simp [hT, ha, h4])
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h3] with y hy _
          using image_eq_zero_of_notMem_tsupport hy
    have h2 : ContinuousAt (realChart n x).symm z₀ :=
      continuousAt_extChartAt_symm'' (mem_extChartAt_target x)
    have h3 : ∀ᶠ z in 𝓝 z₀, ∀ a ∈ 𝒞.t, a ∉ T → 𝒞.θ a ((realChart n x).symm z) = 0 :=
      h2.eventually (by rw [hz₀x]; exact h1)
    filter_upwards [h3] with z hz
    simp only [inChart, glueSmooth, expGlue, G]
    congr 2
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun a ha haT ↦ ?_).symm
    rw [hz a ha haT]; simp
  have hddG : ddcAt (n := n) (glueSmooth 𝒞 δ r hr v) x = ddcEuclid G z₀ := ddcEuclid_congr hG
  have cG : ContDiffAt ℝ 2 G z₀ := by
    have h1 := ((glueSmooth_smooth 𝒞 δ r hr hv.1).inChart_contDiffAt
      (mem_extChartAt_target x)).of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ∞)
    exact h1.congr_of_eventuallyEq hG.symm
  let q : M → ℝ := fun a ↦ th a z₀ * th a z₀ * Real.exp (δ⁻¹ * w a z₀) / F
  have hq0 : ∀ a ∈ T, 0 ≤ q a := fun a _ ↦
    div_nonneg (mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le) hF0.le
  have hq1 : ∑ a ∈ T, q a = 1 := by
    simp only [q]; rw [← Finset.sum_div]; exact div_self hF0.ne'
  set P := ∑ a ∈ T, q a * w a z₀ with hP
  have hcrossT : ∀ a ∈ T, ∀ a' ∈ T, w a z₀ ≤ w a' z₀ + δ := fun a ha a' ha' ↦ by
    rw [hwz, hwz]
    exact hcross a (hTt a ha).1 x (hTt a ha).2 a' (hTt a' ha').1 (hTt a' ha').2
  have hwP : ∀ a ∈ T, w a z₀ ≤ P + δ := fun a ha ↦ by
    calc w a z₀ = ∑ a' ∈ T, q a' * w a z₀ := by rw [← Finset.sum_mul, hq1, one_mul]
      _ ≤ ∑ a' ∈ T, q a' * (w a' z₀ + δ) := Finset.sum_le_sum fun a' ha' ↦
          mul_le_mul_of_nonneg_left (hcrossT a ha a' ha') (hq0 a' ha')
      _ = P + δ := by
          simp only [mul_add, Finset.sum_add_distrib]
          rw [← Finset.sum_mul, hq1, one_mul]
  have hcard : (T.card : ℝ) ≤ 𝒞.t.card := by exact_mod_cast Finset.card_filter_le _ _
  have hcard1 : (1 : ℝ) ≤ 𝒞.t.card := by exact_mod_cast Finset.card_pos.mpr ⟨b, hb⟩
  refine ⟨P, ?_, ?_, ?_⟩
  · calc P ≤ ∑ a ∈ T, q a * C0 := Finset.sum_le_sum fun a ha ↦
          mul_le_mul_of_nonneg_left (by
            rw [hwz]
            exact (le_abs_self _).trans (abs_mollify_le hr (cutInChart_contDiff 𝒞 hv.1 a).continuous
              (abs_cutInChart_le 𝒞 hv0 a) _)) (hq0 a ha)
      _ = C0 := by rw [← Finset.sum_mul, hq1, one_mul]
  · have h1 : F ≤ 𝒞.t.card * Real.exp (δ⁻¹ * (P + δ)) := by
      calc F ≤ ∑ a ∈ T, Real.exp (δ⁻¹ * (P + δ)) := Finset.sum_le_sum fun a ha ↦ by
            have h2 : th a z₀ * th a z₀ ≤ 1 := by
              rw [hthz]
              exact (mul_le_of_le_one_left (𝒞.nonneg a x) (𝒞.le_one a x)).trans (𝒞.le_one a x)
            have h3 : Real.exp (δ⁻¹ * w a z₀) ≤ Real.exp (δ⁻¹ * (P + δ)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hwP a ha) (by positivity))
            calc _ ≤ 1 * Real.exp (δ⁻¹ * w a z₀) :=
                  mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
              _ ≤ _ := by rw [one_mul]; exact h3
        _ = T.card * Real.exp (δ⁻¹ * (P + δ)) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    have h2 := Real.log_le_log hF0 h1
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hδ.le
    have h4 : δ * (Real.log 𝒞.t.card + δ⁻¹ * (P + δ)) = P + δ * (1 + Real.log 𝒞.t.card) := by
      field_simp; ring
    rw [h4, hFg] at h3
    exact h3
  · have hKa : ∀ a ∈ T, ((1 + δ) • formAt χ.val x + ddcEuclid (w a) z₀,
        lam * w a z₀ - δ + Real.log (topDensity h μ x)) ∈ mongeAmpereSet n := fun a ha ↦ by
      have hxs := hTs a ha
      have h1 := hsub a (hTt a ha).1 _ (𝒞.supp a x (hTt a ha).2).2
      have hzt : realChart n a x ∈ (realChart n a).target := (realChart n a).map_source hxs
      have h2 : inChart n (g a) a =ᶠ[𝓝 (realChart n a x)] chartMollify 𝒞 r hr v a := by
        filter_upwards [extChartAt_target_mem_nhds' hzt] with y hy
        simp only [inChart, g]; rw [(realChart n a).right_inv hy]
      have h3 : ((1 + δ) • chartForm ℝ (En n) M χ.val a (realChart n a x) +
          ddcEuclid (inChart n (g a) a) (realChart n a x),
          (lam * chartMollify 𝒞 r hr v a (realChart n a x) - δ) +
            Real.log (chartTopDensity h μ a (realChart n a x))) ∈ mongeAmpereSet n := by
        rw [ddcEuclid_congr h2]
        convert h1 using 2; ring
      have h4 := mongeAmpereSet_transfer R χ (fun x ↦ (hχ x).1) h μ hμ hzt (by
        rw [(realChart n a).left_inv hxs]; exact cw a ha) h3
      rw [(realChart n a).left_inv hxs] at h4
      rw [hwz]
      exact h4
    have hconv := convex_mongeAmpereSet.sum_mem hq0 hq1 hKa
    have hconv2 : ((1 + δ) • formAt χ.val x + ∑ a ∈ T, q a • ddcEuclid (w a) z₀,
        lam * P + Real.log (topDensity h μ x) - δ) ∈ mongeAmpereSet n := by
      convert hconv using 1
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sum, Prod.smul_fst, smul_add, Finset.sum_add_distrib]
        rw [← Finset.sum_smul, hq1, one_smul]
      · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_add, mul_sub,
          Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul, ← Finset.sum_mul, hq1, hP, Finset.mul_sum]
        have : ∀ a, q a * (lam * w a z₀) = lam * (q a * w a z₀) := fun a ↦ by ring
        simp only [this]
        ring
    set C1 : ℝ := 5 * 𝒞.t.card * Real.exp 1 * C with hC1d
    have hpsd :
        Psd (ddcEuclid G z₀ - ∑ a ∈ T, q a • ddcEuclid (w a) z₀ + (C1 * δ) • formAt χ.val x) := by
      refine ⟨((ddcEuclid_oneOne cG).sub (oneOne_sum T fun a ha ↦
        (ddcEuclid_oneOne ((cw a ha).of_le (by simp))).smul _)).add ((hχ x).1.smul _), fun u ↦ ?_⟩
      set qu := formAt χ.val x ![u, I • u] with hqu
      have hqu0 : 0 ≤ qu := (hχ x).psd.2 u
      have cth2 : ∀ a, ContDiffAt ℝ 2 (th a) z₀ := fun a ↦ (cth a).of_le (by simp)
      have cw2 : ∀ a ∈ T, ContDiffAt ℝ 2 (w a) z₀ := fun a ha ↦ (cw a ha).of_le (by simp)
      have l1 := secondDeriv_logsum T (fun a _ ↦ cth2 a) cw2 hδ hF0 u
      have l2 := secondDeriv_logsum T (fun a _ ↦ cth2 a) cw2 hδ hF0 (I • u)
      have hsumq : (∑ a ∈ T, q a • ddcEuclid (w a) z₀) ![u, I • u] =
          ∑ a ∈ T, q a * (secondDeriv (w a) z₀ u + secondDeriv (w a) z₀ (I • u)) := by
        rw [ContinuousAlternatingMap.sum_apply]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [ContinuousAlternatingMap.smul_apply, ddcEuclid_quad (cw2 a ha), smul_eq_mul]
      have herr : -(5 * 𝒞.t.card * Real.exp 1 * C * δ * qu) ≤
          2 * δ * ∑ a ∈ T, (Real.exp (δ⁻¹ * w a z₀) / F) *
            (2 * th a z₀ * secondDeriv (th a) z₀ u -
              1 / 2 * secondDeriv (fun y ↦ th a y * th a y) z₀ u) +
          2 * δ * ∑ a ∈ T, (Real.exp (δ⁻¹ * w a z₀) / F) *
            (2 * th a z₀ * secondDeriv (th a) z₀ (I • u) -
              1 / 2 * secondDeriv (fun y ↦ th a y * th a y) z₀ (I • u)) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        have h1 : ∀ a ∈ T, -(Real.exp 1 * (5 / 2 * C * qu)) ≤
            (Real.exp (δ⁻¹ * w a z₀) / F) * (2 * th a z₀ * secondDeriv (th a) z₀ u -
              1 / 2 * secondDeriv (fun y ↦ th a y * th a y) z₀ u) +
            (Real.exp (δ⁻¹ * w a z₀) / F) * (2 * th a z₀ * secondDeriv (th a) z₀ (I • u) -
              1 / 2 * secondDeriv (fun y ↦ th a y * th a y) z₀ (I • u)) := fun a ha ↦ by
          have k1 := (hC1 a (hTt a ha).1 x).2 u
          have k2 := (hC2 a (hTt a ha).1 x).2 u
          have e1 : ddcAt (n := n) (𝒞.θ a) x ![u, I • u] =
            secondDeriv (th a) z₀ u + secondDeriv (th a) z₀ (I • u) :=
            ddcEuclid_quad (cth2 a) u
          have e2 : ddcAt (n := n) (fun y ↦ 𝒞.θ a y * 𝒞.θ a y) x ![u, I • u] =
              secondDeriv (fun y ↦ th a y * th a y) z₀ u + secondDeriv (fun y ↦ th a y * th a y) z₀
                (I • u) :=
            ddcEuclid_quad ((cth2 a).mul (cth2 a)) u
          rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
            e1] at k1
          rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
            e2] at k2
          have t0 : 0 ≤ th a z₀ := by rw [hthz]; exact 𝒞.nonneg a x
          have t1 : th a z₀ ≤ 1 := by rw [hthz]; exact 𝒞.le_one a x
          have k3 : -(5 / 2 * C * qu) ≤
              2 * th a z₀ * (secondDeriv (th a) z₀ u + secondDeriv (th a) z₀ (I • u)) - 1 / 2 *
                (secondDeriv (fun y ↦ th a y * th a y) z₀ u +
                  secondDeriv (fun y ↦ th a y * th a y) z₀ (I • u)) := by
            have k4 : -(C * qu) ≤ secondDeriv (th a) z₀ u + secondDeriv (th a) z₀ (I • u) :=
              by linarith
            have k5 := mul_le_mul_of_nonneg_left k4 (by positivity : 0 ≤ 2 * th a z₀)
            have k6 : 2 * th a z₀ * (C * qu) ≤ 2 * (C * qu) := by
              have : 0 ≤ C * qu := by positivity
              nlinarith
            linarith
          have k7 : Real.exp (δ⁻¹ * w a z₀) / F ≤ Real.exp 1 := by
            rw [div_le_iff₀ hF0]
            have k8 : Real.exp (δ⁻¹ * w b z₀) ≤ F := by
              rw [hFg, hwz]; exact exp_le_expGlue 𝒞 δ r hr v hb hbx
            calc Real.exp (δ⁻¹ * w a z₀) ≤ Real.exp (1 + δ⁻¹ * w b z₀) := by
                  refine Real.exp_le_exp.mpr ?_
                  have := mul_le_mul_of_nonneg_left (hcrossT a ha b hbT)
                    (by positivity : 0 ≤ δ⁻¹)
                  rw [mul_add, inv_mul_cancel₀ hδ.ne'] at this
                  linarith
              _ = Real.exp 1 * Real.exp (δ⁻¹ * w b z₀) := Real.exp_add _ _
              _ ≤ _ := mul_le_mul_of_nonneg_left k8 (Real.exp_pos _).le
          have k9 : 0 ≤ Real.exp (δ⁻¹ * w a z₀) / F := by positivity
          have k10 : 0 ≤ 5 / 2 * C * qu := by positivity
          have k11 := mul_le_mul_of_nonneg_left k3 k9
          have k12 := mul_le_mul_of_nonneg_right k7 k10
          linarith
        have h2 := Finset.sum_le_sum h1
        rw [Finset.sum_const, nsmul_eq_mul] at h2
        have h3 : -((𝒞.t.card : ℝ) * (Real.exp 1 * (5 / 2 * C * qu))) ≤
            T.card * -(Real.exp 1 * (5 / 2 * C * qu)) := by
          have : 0 ≤ Real.exp 1 * (5 / 2 * C * qu) := by positivity
          nlinarith
        have h4 := mul_le_mul_of_nonneg_left (h3.trans h2) (by positivity : 0 ≤ 2 * δ)
        linarith
      rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply, hsumq,
        ContinuousAlternatingMap.smul_apply, ddcEuclid_quad cG, smul_eq_mul]
      have l3 : ∑ a ∈ T, q a * (secondDeriv (w a) z₀ u + secondDeriv (w a) z₀ (I • u)) =
          ∑ a ∈ T, (th a z₀ * th a z₀ * Real.exp (δ⁻¹ * w a z₀) / F) * secondDeriv (w a) z₀ u +
          ∑ a ∈ T, (th a z₀ * th a z₀ * Real.exp (δ⁻¹ * w a z₀) / F) * secondDeriv (w a) z₀
            (I • u) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by simp only [q]; ring
      rw [l3, hC1d]
      have l1' : _ ≤ secondDeriv G z₀ u := l1
      have l2' : _ ≤ secondDeriv G z₀ (I • u) := l2
      linarith
    have h5 := mongeAmpereSet_add_psd hconv2 hpsd
    rw [hddG]
    convert h5 using 2
    module

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
