/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import MathlibExt.Analysis.Complex.RectilinearCycle
import MathlibExt.Analysis.Complex.SeveralVariables.Analytic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Additive splitting of holomorphic functions with bounds

Let `K` be a compact set that is a product of a rectangle in one complex coordinate with a compact
set. A holomorphic function defined near the part of `K` where the real part of this coordinate
equals `s` is the difference of a holomorphic function near the part of `K` where it is at most `s`
and a holomorphic function near the part where it is at least `s`. The open sets do not depend on
the function, and the two functions are bounded by a constant multiple of a bound of the given
function.
-/

public section

open Set Complex MeasureTheory

open scoped Interval

namespace MathlibExt.Analysis.Complex.SeveralVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- An integral over a segment of a holomorphic function of two variables is holomorphic in the
remaining variable. -/
private theorem differentiableOn_integral {Φ : E × ℂ → ℂ} {O : Set (E × ℂ)} (hO : IsOpen O)
    (hΦ : DifferentiableOn ℂ Φ O) {γ : ℝ → ℂ} (hγ : Continuous γ) {a b : ℝ} {N : Set E}
    (hN : IsOpen N) (h : ∀ z ∈ N, ∀ t ∈ [[a, b]], (z, γ t) ∈ O) :
    DifferentiableOn ℂ (fun z ↦ ∫ t in a..b, Φ (z, γ t)) N := by
  intro z hz
  have hmaps : MapsTo (fun p : E × ℝ ↦ (p.1, γ p.2)) (N ×ˢ [[a, b]]) O :=
    fun p hp ↦ h p.1 hp.1 p.2 hp.2
  have hcont : Continuous (fun p : E × ℝ ↦ (p.1, γ p.2)) := by fun_prop
  have hderiv (p : E × ℝ) (hp : p ∈ N ×ˢ [[a, b]]) :
      HasFDerivAt (fun y ↦ Φ (y, γ p.2))
        ((fderiv ℂ Φ (p.1, γ p.2)).comp (ContinuousLinearMap.inl ℂ E ℂ)) p.1 := by
    have h₁ := (hΦ.differentiableAt (hO.mem_nhds (hmaps hp))).hasFDerivAt
    exact h₁.comp p.1 (hasFDerivAt_prodMk_left p.1 (γ p.2))
  have hC : ContinuousOn (fderiv ℂ Φ) O :=
    (MathlibExt.SeveralComplexVariables.contDiffOn_of_differentiableOn_of_isOpen (n := 1) hO
      hΦ).continuousOn_fderiv_of_isOpen hO le_rfl
  refine (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℂ)
    (f := fun z t ↦ Φ (z, γ t)) (hN.mem_nhds hz) (hΦ.continuousOn.comp hcont.continuousOn hmaps)
    (fun t ht y hy ↦ (hderiv (y, t) ⟨hy, ht⟩).differentiableAt.differentiableWithinAt)
    ?_).differentiableAt.differentiableWithinAt
  refine (((ContinuousLinearMap.compL ℂ E (E × ℂ) ℂ).flip
    (ContinuousLinearMap.inl ℂ E ℂ)).continuous.comp_continuousOn
      (hC.comp hcont.continuousOn hmaps)).congr fun p hp ↦ ?_
  exact (hderiv p hp).fderiv

/-- **Cauchy's formula for rectangles.** -/
private theorem boundaryIntegral_div_sub {x₀ x₁ y₀ y₁ : ℝ} {w : ℂ} (hx₀ : x₀ < w.re)
    (hx₁ : w.re < x₁) (hy₀ : y₀ < w.im) (hy₁ : w.im < y₁) {u : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hu : DifferentiableOn ℂ u V) (hsub : [[x₀, x₁]] ×ℂ [[y₀, y₁]] ⊆ V) :
    (RectilinearRectangle.ofBounds x₀ x₁ y₀ y₁).boundaryIntegral (fun ζ ↦ u ζ / (ζ - w)) =
      (2 * Real.pi * I) * u w := by
  have hx : x₀ ≤ x₁ := (hx₀.trans hx₁).le
  have hy : y₀ ≤ y₁ := (hy₀.trans hy₁).le
  have hwV : w ∈ V := hsub ⟨by rw [uIcc_of_le hx]; exact ⟨hx₀.le, hx₁.le⟩,
    by rw [uIcc_of_le hy]; exact ⟨hy₀.le, hy₁.le⟩⟩
  have hG : DifferentiableOn ℂ (dslope u w) V :=
    (Complex.differentiableOn_dslope (hV.mem_nhds hwV)).2 hu
  have h₀ := (RectilinearRectangle.ofBounds x₀ x₁ y₀ y₁).boundaryIntegral_eq_zero
    (f := dslope u w) (hG.mono (by
      simpa only [RectilinearRectangle.carrier, Complex.Rectangle,
        RectilinearRectangle.ofBounds_first_re, RectilinearRectangle.ofBounds_second_re,
        RectilinearRectangle.ofBounds_first_im, RectilinearRectangle.ofBounds_second_im]
        using hsub))
  have h₁ := RectilinearRectangle.boundaryIntegral_ofBounds_inv_sub_eq_two_pi_mul_I
    hx₀ hx₁ hy₀ hy₁
  -- Compare the integrals on every side.
  have hside {γ : ℝ → ℂ} (hγ : Continuous γ) {a b : ℝ} (h : ∀ t ∈ [[a, b]], γ t ∈ V ∧ γ t ≠ w) :
      ∫ t in a..b, dslope u w (γ t) =
        (∫ t in a..b, u (γ t) / (γ t - w)) - u w * ∫ t in a..b, (γ t - w)⁻¹ := by
    have hinv : ContinuousOn (fun t ↦ (γ t - w)⁻¹) [[a, b]] :=
      (hγ.sub continuous_const).continuousOn.inv₀ fun t ht ↦ sub_ne_zero.2 (h t ht).2
    have hquot : ContinuousOn (fun t ↦ u (γ t) / (γ t - w)) [[a, b]] := by
      simp only [div_eq_mul_inv]
      exact (hu.continuousOn.comp hγ.continuousOn fun t ht ↦ (h t ht).1).mul hinv
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      hquot.intervalIntegrable (hinv.intervalIntegrable.const_mul _)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    change dslope u w (γ t) = u (γ t) / (γ t - w) - u w * (γ t - w)⁻¹
    rw [dslope_of_ne _ (h t ht).2, slope_def_field]
    ring
  have hre (x y : ℝ) : ((x : ℂ) + y * I).re = x := by simp
  have him (x y : ℝ) : ((x : ℂ) + y * I).im = y := by simp
  have hbottom := hside (γ := fun x ↦ (x : ℂ) + (y₀ : ℂ) * I) (by fun_prop) (a := x₀) (b := x₁)
    fun t ht ↦ ⟨hsub ⟨by rw [mem_preimage, hre]; exact ht,
      by rw [mem_preimage, him]; exact left_mem_uIcc⟩, fun h ↦ hy₀.ne (by rw [← h, him])⟩
  have htop := hside (γ := fun x ↦ (x : ℂ) + (y₁ : ℂ) * I) (by fun_prop) (a := x₀) (b := x₁)
    fun t ht ↦ ⟨hsub ⟨by rw [mem_preimage, hre]; exact ht,
      by rw [mem_preimage, him]; exact right_mem_uIcc⟩, fun h ↦ hy₁.ne' (by rw [← h, him])⟩
  have hright := hside (γ := fun y ↦ (x₁ : ℂ) + (y : ℂ) * I) (by fun_prop) (a := y₀) (b := y₁)
    fun t ht ↦ ⟨hsub ⟨by rw [mem_preimage, hre]; exact right_mem_uIcc,
      by rw [mem_preimage, him]; exact ht⟩, fun h ↦ hx₁.ne' (by rw [← h, hre])⟩
  have hleft := hside (γ := fun y ↦ (x₀ : ℂ) + (y : ℂ) * I) (by fun_prop) (a := y₀) (b := y₁)
    fun t ht ↦ ⟨hsub ⟨by rw [mem_preimage, hre]; exact left_mem_uIcc,
      by rw [mem_preimage, him]; exact ht⟩, fun h ↦ hx₀.ne (by rw [← h, hre])⟩
  simp only [RectilinearRectangle.boundaryIntegral, RectilinearRectangle.ofBounds_first_re,
    RectilinearRectangle.ofBounds_second_re, RectilinearRectangle.ofBounds_first_im,
    RectilinearRectangle.ofBounds_second_im, smul_eq_mul] at h₀ h₁ ⊢
  rw [hbottom, htop, hright, hleft] at h₀
  linear_combination h₀ + u w * h₁

/-- The integral over a segment of the Cauchy kernel applied to a bounded function: it is
holomorphic and bounded away from the segment. -/
private theorem side_integral {ℓ : E →L[ℂ] ℂ} {v : E} {Ω U : Set E} {V : Set ℂ} (hΩ : IsOpen Ω)
    (hUV : ∀ z ∈ U, ∀ ζ ∈ V, z + (ζ - ℓ z) • v ∈ Ω) {γ : ℝ → ℂ} (hγ : Continuous γ) {a b ε : ℝ}
    (hε : 0 < ε) (hγV : ∀ t ∈ [[a, b]], γ t ∈ V) {N : Set E} (hN : IsOpen N) (hNU : N ⊆ U)
    (hdist : ∀ z ∈ N, ∀ t ∈ [[a, b]], ε ≤ ‖γ t - ℓ z‖) {f : E → ℂ} {B : ℝ}
    (hf : DifferentiableOn ℂ f Ω) (hB : ∀ z ∈ Ω, ‖f z‖ ≤ B) :
    DifferentiableOn ℂ (fun z ↦ ∫ t in a..b, f (z + (γ t - ℓ z) • v) / (γ t - ℓ z)) N ∧
      ∀ z ∈ N, ‖∫ t in a..b, f (z + (γ t - ℓ z) • v) / (γ t - ℓ z)‖ ≤ B / ε * |b - a| := by
  have hm : Continuous fun p : E × ℂ ↦ p.1 + (p.2 - ℓ p.1) • v := by fun_prop
  constructor
  · have hO : IsOpen {p : E × ℂ | p.1 + (p.2 - ℓ p.1) • v ∈ Ω ∧ p.2 - ℓ p.1 ≠ 0} :=
      (hΩ.preimage hm).inter (isOpen_ne.preimage (by fun_prop))
    refine differentiableOn_integral (Φ := fun p ↦ f (p.1 + (p.2 - ℓ p.1) • v) / (p.2 - ℓ p.1)) hO
      ?_ hγ hN fun z hz t ht ↦ ⟨hUV z (hNU hz) _ (hγV t ht), ?_⟩
    · have hd : Differentiable ℂ fun p : E × ℂ ↦ p.2 - ℓ p.1 := by fun_prop
      have hm' : Differentiable ℂ fun p : E × ℂ ↦ p.1 + (p.2 - ℓ p.1) • v := by fun_prop
      simp only [div_eq_mul_inv]
      have h₁ : DifferentiableOn ℂ (fun p : E × ℂ ↦ f (p.1 + (p.2 - ℓ p.1) • v))
          {p : E × ℂ | p.1 + (p.2 - ℓ p.1) • v ∈ Ω ∧ p.2 - ℓ p.1 ≠ 0} :=
        hf.comp hm'.differentiableOn fun p hp ↦ hp.1
      have h₂ : DifferentiableOn ℂ (fun p : E × ℂ ↦ (p.2 - ℓ p.1)⁻¹)
          {p : E × ℂ | p.1 + (p.2 - ℓ p.1) • v ∈ Ω ∧ p.2 - ℓ p.1 ≠ 0} :=
        fun p hp ↦ ((hd p).inv hp.2).differentiableWithinAt
      exact h₁.mul h₂
    · exact norm_pos_iff.1 (hε.trans_le (hdist z hz t ht))
  · intro z hz
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    have ht' : t ∈ [[a, b]] := uIoc_subset_uIcc ht
    have h₁ := hB _ (hUV z (hNU hz) _ (hγV t ht'))
    rw [norm_div]
    exact div_le_div₀ ((norm_nonneg _).trans h₁) h₁ hε (hdist z hz t ht')

/-- **Additive splitting with bounds.** Let `ℓ` be a linear coordinate with a vector `v` such that
`ℓ v = 1`. Let `K` be a compact set such that the imaginary part of `ℓ` on `K` lies in `[a, b]` and
`K` contains, for every point `z` of `K`, the points of the line through `z` in the direction `v`
whose coordinate is `s + i y` with `y` in `[a, b]`. A bounded holomorphic function near the set
where `Re ℓ = s` in `K` is, near this set, the difference of bounded holomorphic functions near the
sets where `Re ℓ ≤ s` and `Re ℓ ≥ s` in `K`. -/
theorem exists_bounded_splitting {K : Set E} (hK : IsCompact K) (ℓ : E →L[ℂ] ℂ) {v : E}
    (hv : ℓ v = 1) {a b s : ℝ} (him : ∀ z ∈ K, (ℓ z).im ∈ Icc a b)
    (hbox : ∀ z ∈ K, ∀ y ∈ Icc a b, z + ((s : ℂ) + y * I - ℓ z) • v ∈ K) {Ω : Set E}
    (hΩ : IsOpen Ω) (hKΩ : ∀ z ∈ K, (ℓ z).re = s → z ∈ Ω) :
    ∃ (Ω₁ Ω₂ : Set E) (C : ℝ), IsOpen Ω₁ ∧ IsOpen Ω₂ ∧ 0 ≤ C ∧
      (∀ z ∈ K, (ℓ z).re ≤ s → z ∈ Ω₁) ∧ (∀ z ∈ K, s ≤ (ℓ z).re → z ∈ Ω₂) ∧ Ω₁ ∩ Ω₂ ⊆ Ω ∧
      ∀ (f : E → ℂ) (B : ℝ), DifferentiableOn ℂ f Ω → (∀ z ∈ Ω, ‖f z‖ ≤ B) →
        ∃ f₁ f₂ : E → ℂ, DifferentiableOn ℂ f₁ Ω₁ ∧ DifferentiableOn ℂ f₂ Ω₂ ∧
          (∀ z ∈ Ω₁, ‖f₁ z‖ ≤ C * B) ∧ (∀ z ∈ Ω₂, ‖f₂ z‖ ≤ C * B) ∧
          ∀ z ∈ Ω₁ ∩ Ω₂, f z = f₁ z - f₂ z := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨∅, ∅, 0, isOpen_empty, isOpen_empty, le_rfl, by simp, by simp, by simp,
      fun f B _ _ ↦ ⟨0, 0, by simp, by simp, by simp, by simp, by simp⟩⟩
  have hab : a ≤ b := (him z₀ hz₀).1.trans (him z₀ hz₀).2
  have hm : Continuous fun p : E × ℂ ↦ p.1 + (p.2 - ℓ p.1) • v := by fun_prop
  have hℓm (z : E) (ζ : ℂ) : ℓ (z + (ζ - ℓ z) • v) = ζ := by
    rw [map_add, map_smul, hv, smul_eq_mul, mul_one, add_sub_cancel]
  -- A neighbourhood of `K` times a neighbourhood of the segment.
  let S₀ : Set ℂ := (fun y : ℝ ↦ (s : ℂ) + y * I) '' Icc a b
  have hS₀ : IsCompact S₀ := isCompact_Icc.image (by fun_prop)
  obtain ⟨U, V, hU, hV, hKU, hSV, hUV⟩ := generalized_tube_lemma hK hS₀ (hΩ.preimage hm) (by
    rintro ⟨z, ζ⟩ ⟨hz, y, hy, rfl⟩
    exact hKΩ _ (hbox z hz y hy) (by rw [hℓm]; simp))
  have hUV' (z : E) (hz : z ∈ U) (ζ : ℂ) (hζ : ζ ∈ V) : z + (ζ - ℓ z) • v ∈ Ω :=
    hUV (show (z, ζ) ∈ U ×ˢ V from ⟨hz, hζ⟩)
  obtain ⟨δ', hδ', hthick⟩ := hS₀.exists_thickening_subset_open hV hSV
  obtain ⟨δ, hδ, hδδ⟩ : ∃ δ > 0, δ + δ < δ' := ⟨δ' / 3, by positivity, by linarith⟩
  have hx : s - δ ≤ s + δ := by linarith
  have hy : a - δ ≤ b + δ := by linarith
  have hrect (x y : ℝ) (hx' : x ∈ [[s - δ, s + δ]]) (hy' : y ∈ [[a - δ, b + δ]]) :
      (x : ℂ) + y * I ∈ V := by
    rw [uIcc_of_le hx] at hx'
    rw [uIcc_of_le hy] at hy'
    refine hthick (Metric.mem_thickening_iff.2 ⟨(s : ℂ) + (max a (min b y) : ℝ) * I,
      ⟨_, ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, rfl⟩, ?_⟩)
    have h₁ : |y - max a (min b y)| ≤ δ := by
      rw [abs_le]
      rcases le_total y b with h | h
      · rw [min_eq_right h]
        rcases le_total a y with h' | h'
        · rw [max_eq_right h']
          constructor <;> linarith
        · rw [max_eq_left h']
          constructor <;> linarith [hy'.1]
      · rw [min_eq_left h, max_eq_right hab]
        constructor <;> linarith [hy'.2]
    have h₂ : |x - s| ≤ δ := by
      rw [abs_le]
      constructor <;> linarith [hx'.1, hx'.2]
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, sub_im, add_im, mul_im, zero_add]
    linarith
  have hreg : Continuous fun z ↦ (ℓ z).re := by fun_prop
  have himg : Continuous fun z ↦ (ℓ z).im := by fun_prop
  let Ω₁ : Set E := U ∩ {z | (ℓ z).re < s + δ / 2 ∧ a - δ / 2 < (ℓ z).im ∧ (ℓ z).im < b + δ / 2}
  let Ω₂ : Set E := U ∩ {z | s - δ / 2 < (ℓ z).re ∧ a - δ / 2 < (ℓ z).im ∧ (ℓ z).im < b + δ / 2}
  have hΩ₁ : IsOpen Ω₁ := hU.inter ((isOpen_lt hreg continuous_const).inter
    ((isOpen_lt continuous_const himg).inter (isOpen_lt himg continuous_const)))
  have hΩ₂ : IsOpen Ω₂ := hU.inter ((isOpen_lt continuous_const hreg).inter
    ((isOpen_lt continuous_const himg).inter (isOpen_lt himg continuous_const)))
  have hre' (x y : ℝ) (w : ℂ) : |x - w.re| ≤ ‖(x : ℂ) + y * I - w‖ := by
    simpa using Complex.abs_re_le_norm ((x : ℂ) + y * I - w)
  have him' (x y : ℝ) (w : ℂ) : |y - w.im| ≤ ‖(x : ℂ) + y * I - w‖ := by
    simpa using Complex.abs_im_le_norm ((x : ℂ) + y * I - w)
  refine ⟨Ω₁, Ω₂, 8 + 2 / δ * (b - a + 2 * δ), hΩ₁, hΩ₂, by positivity, fun z hz h ↦ ⟨hKU hz, ?_⟩,
    fun z hz h ↦ ⟨hKU hz, ?_⟩, fun z hz ↦ ?_, fun f B hf hB ↦ ?_⟩
  · exact ⟨by linarith, by linarith [(him z hz).1], by linarith [(him z hz).2]⟩
  · exact ⟨by linarith, by linarith [(him z hz).1], by linarith [(him z hz).2]⟩
  · have h₁ := hUV' z hz.1.1 (ℓ z) (by
      have h₂ := hrect (ℓ z).re (ℓ z).im
        (by rw [uIcc_of_le hx]; exact ⟨by linarith [hz.2.2.1], by linarith [hz.1.2.1]⟩)
        (by rw [uIcc_of_le hy]; exact ⟨by linarith [hz.1.2.2.1], by linarith [hz.1.2.2.2]⟩)
      rwa [Complex.re_add_im] at h₂)
    rwa [sub_self, zero_smul, add_zero] at h₁
  -- The integrals over the four sides.
  have hbottom := side_integral hΩ hUV' (γ := fun x ↦ (x : ℂ) + ((a - δ : ℝ) : ℂ) * I)
    (by fun_prop) (a := s - δ) (b := s + δ) (half_pos hδ)
    (fun t ht ↦ hrect t _ ht left_mem_uIcc) (N := Ω₁ ∪ Ω₂) (hΩ₁.union hΩ₂)
    (union_subset inter_subset_left inter_subset_left) (fun z hz t ht ↦ by
      have h₁ : a - δ / 2 < (ℓ z).im := hz.elim (fun h ↦ h.2.2.1) fun h ↦ h.2.2.1
      refine le_trans ?_ (him' _ _ _)
      rw [abs_of_neg (by linarith)]
      linarith) hf hB
  have htop := side_integral hΩ hUV' (γ := fun x ↦ (x : ℂ) + ((b + δ : ℝ) : ℂ) * I)
    (by fun_prop) (a := s - δ) (b := s + δ) (half_pos hδ)
    (fun t ht ↦ hrect t _ ht right_mem_uIcc) (N := Ω₁ ∪ Ω₂) (hΩ₁.union hΩ₂)
    (union_subset inter_subset_left inter_subset_left) (fun z hz t ht ↦ by
      have h₁ : (ℓ z).im < b + δ / 2 := hz.elim (fun h ↦ h.2.2.2) fun h ↦ h.2.2.2
      refine le_trans ?_ (him' _ _ _)
      rw [abs_of_pos (by linarith)]
      linarith) hf hB
  have hright := side_integral hΩ hUV' (γ := fun y ↦ ((s + δ : ℝ) : ℂ) + (y : ℂ) * I)
    (by fun_prop) (a := a - δ) (b := b + δ) (half_pos hδ)
    (fun t ht ↦ hrect _ t right_mem_uIcc ht) (N := Ω₁) hΩ₁ inter_subset_left (fun z hz t ht ↦ by
      refine le_trans ?_ (hre' _ _ _)
      rw [abs_of_pos (by linarith [hz.2.1])]
      linarith [hz.2.1]) hf hB
  have hleft := side_integral hΩ hUV' (γ := fun y ↦ ((s - δ : ℝ) : ℂ) + (y : ℂ) * I)
    (by fun_prop) (a := a - δ) (b := b + δ) (half_pos hδ)
    (fun t ht ↦ hrect _ t left_mem_uIcc ht) (N := Ω₂) hΩ₂ inter_subset_left (fun z hz t ht ↦ by
      refine le_trans ?_ (hre' _ _ _)
      rw [abs_of_neg (by linarith [hz.2.1])]
      linarith [hz.2.1]) hf hB
  have hc : ‖(2 * Real.pi * I : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_two]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hB₀ {z : E} (hz : z ∈ Ω₁ ∪ Ω₂) : 0 ≤ B := by
    have hzU : z ∈ U := hz.elim (fun h ↦ h.1) fun h ↦ h.1
    exact (norm_nonneg _).trans (hB _ (hUV' z hzU _ (hrect (s - δ) (a - δ) left_mem_uIcc
      left_mem_uIcc)))
  have hlen₁ : |s + δ - (s - δ)| = 2 * δ := by
    rw [abs_of_pos (by linarith)]
    ring
  have hlen₂ : |b + δ - (a - δ)| = b - a + 2 * δ := by
    rw [abs_of_pos (by linarith)]
    ring
  rw [hlen₁] at hbottom htop
  rw [hlen₂] at hright hleft
  have hδ' : B / (δ / 2) * (2 * δ) = 4 * B := by
    field_simp
    ring
  have hδ'' : B / (δ / 2) = 2 / δ * B := by
    field_simp
  rw [hδ'] at hbottom htop
  rw [hδ''] at hright hleft
  refine ⟨fun z ↦ (2 * Real.pi * I : ℂ)⁻¹ *
      ((∫ x in s - δ..s + δ, f (z + ((x : ℂ) + ((a - δ : ℝ) : ℂ) * I - ℓ z) • v) /
          ((x : ℂ) + ((a - δ : ℝ) : ℂ) * I - ℓ z)) -
        (∫ x in s - δ..s + δ, f (z + ((x : ℂ) + ((b + δ : ℝ) : ℂ) * I - ℓ z) • v) /
          ((x : ℂ) + ((b + δ : ℝ) : ℂ) * I - ℓ z)) +
        I * ∫ y in a - δ..b + δ, f (z + (((s + δ : ℝ) : ℂ) + (y : ℂ) * I - ℓ z) • v) /
          (((s + δ : ℝ) : ℂ) + (y : ℂ) * I - ℓ z)),
    fun z ↦ (2 * Real.pi * I : ℂ)⁻¹ *
      (I * ∫ y in a - δ..b + δ, f (z + (((s - δ : ℝ) : ℂ) + (y : ℂ) * I - ℓ z) • v) /
          (((s - δ : ℝ) : ℂ) + (y : ℂ) * I - ℓ z)), ?_, ?_, fun z hz ↦ ?_, fun z hz ↦ ?_,
    fun z hz ↦ ?_⟩
  · exact (((hbottom.1.mono subset_union_left).sub (htop.1.mono subset_union_left)).add
      (hright.1.const_mul I)).const_mul _
  · exact (hleft.1.const_mul I).const_mul _
  · have hB' := hB₀ (Or.inl hz)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans ?_
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
    rw [norm_mul, norm_I, one_mul]
    have h₁ := hbottom.2 z (Or.inl hz)
    have h₂ := htop.2 z (Or.inl hz)
    have h₃ := hright.2 z hz
    calc _ ≤ 4 * B + 4 * B + 2 / δ * B * (b - a + 2 * δ) := add_le_add (add_le_add h₁ h₂) h₃
      _ = _ := by ring
  · have hB' := hB₀ (Or.inr hz)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans ?_
    rw [norm_mul, norm_I, one_mul]
    refine (hleft.2 z hz).trans ?_
    calc _ ≤ 8 * B + 2 / δ * B * (b - a + 2 * δ) := le_add_of_nonneg_left (by positivity)
      _ = _ := by ring
  · -- Cauchy's formula on the line through `z`.
    have h₁ : (ℓ z).re ∈ Ioo (s - δ) (s + δ) := ⟨by linarith [hz.2.2.1], by linarith [hz.1.2.1]⟩
    have h₂ : (ℓ z).im ∈ Ioo (a - δ) (b + δ) :=
      ⟨by linarith [hz.1.2.2.1], by linarith [hz.1.2.2.2]⟩
    have hline : Differentiable ℂ fun ζ : ℂ ↦ z + (ζ - ℓ z) • v := by fun_prop
    have h₃ := boundaryIntegral_div_sub h₁.1 h₁.2 h₂.1 h₂.2
      (u := fun ζ ↦ f (z + (ζ - ℓ z) • v)) (V := (fun ζ : ℂ ↦ z + (ζ - ℓ z) • v) ⁻¹' Ω)
      (hΩ.preimage hline.continuous) (hf.comp hline.differentiableOn fun _ h ↦ h) (fun ζ hζ ↦ by
        have h := hUV' z hz.1.1 _ (hrect ζ.re ζ.im hζ.1 hζ.2)
        rwa [Complex.re_add_im] at h)
    simp only [RectilinearRectangle.boundaryIntegral, RectilinearRectangle.ofBounds_first_re,
      RectilinearRectangle.ofBounds_second_re, RectilinearRectangle.ofBounds_first_im,
      RectilinearRectangle.ofBounds_second_im, smul_eq_mul, sub_self, zero_smul, add_zero] at h₃
    have hπ : (2 * Real.pi * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    rw [← mul_sub, h₃, inv_mul_cancel_left₀ hπ]

end MathlibExt.Analysis.Complex.SeveralVariables
