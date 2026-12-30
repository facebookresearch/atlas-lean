/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal.GaussianSuperposition
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Contour sums

Let `L` and `L'` be continuous in the upper half plane and `O(exp(-π Im w))` as `Im w → ∞`
(`Decays`), and let `K` be holomorphic there with `K(-1 / w) wᵏ = w² L(w)` and
`K(w + 1) + K(w - 1) - 2 K(w) = 2 L'(w)` (`KernelTriple`). For `s ≥ 0`, `contourSum k L L' s` is
then the sum of four integrals against `exp(π i s w)`: of `K(w + 1)` from `-1` to `i`, of `K(w - 1)`
from `1` to `i`, of `-2 K(w)` from `0` to `i` and of `2 L'(w)` from `i` to `i∞`. Its sign
(`contourSum_sign`) and its value at `s = 0` (`contourSum_zero`) follow from the behaviour of `K` on
the imaginary axis and as `Im w → ∞`, uniformly for `|Re w| ≤ 1`.

Now let `4` divide `k`, let `L` and `L'` satisfy `Decays`, and let `L'(w + 1) = L(w) = L'(w - 1)`
for `Im w > 0`. Then in dimension `2k` the contour sum for `s = ‖x‖²` is a Schwartz function of `x`,
and its Fourier transform is the contour sum with `L` and `L'` exchanged
(`exists_schwartzMap_contourSum`).

Such sums of contour integrals are due to M. S. Viazovska, The sphere packing problem in dimension
8, Ann. of Math. (2) 185 (2017), arXiv:1603.04246; their properties are formalized here.
-/

open Complex MeasureTheory Filter Set Asymptotics
open scoped Topology Real SchwartzMap FourierTransform

namespace MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal

@[expose] public section

-- The point `a + i t`.
noncomputable def line (a t : ℝ) : ℂ := a + t * I

-- The sum of the four contour integrals, in terms of a parameter `u = a + i t`: in turn
-- `w = -1 - 1 / u` with `a = -1 / 2`, `w = 1 - 1 / u` with `a = 1 / 2`, and `w = -1 / u` and
-- `w = u` with `a = 0`.
noncomputable def contourSum (k : ℕ) (L L' : ℂ → ℂ) (s : ℝ) : ℂ :=
  superpose (volume.restrict (Ioi (1 / 2)))
      (fun t ↦ -I * ((line (-(1 / 2)) t ^ k)⁻¹ * L (line (-(1 / 2)) t)))
      (fun t ↦ (-1 : ℝ) + -1 / line (-(1 / 2)) t) s +
    superpose (volume.restrict (Ioi (1 / 2)))
      (fun t ↦ -I * ((line (1 / 2) t ^ k)⁻¹ * L (line (1 / 2) t)))
      (fun t ↦ (1 : ℝ) + -1 / line (1 / 2) t) s +
    (superpose (volume.restrict (Ioi 1)) (fun t ↦ 2 * I * ((line 0 t ^ k)⁻¹ * L (line 0 t)))
      (fun t ↦ (0 : ℝ) + -1 / line 0 t) s +
    superpose (volume.restrict (Ioi 1)) (fun t ↦ 2 * I * L' (line 0 t)) (line 0) s)

-- The function `L` is continuous in the upper half plane and `O(exp(-π Im w))` as `Im w → ∞`.
structure Decays (L : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn L {w | 0 < w.im}
  isBigO : L =O[comap im atTop] fun w ↦ rexp (-(π * w.im))

-- The kernel `K` is holomorphic in the upper half plane, where `K(-1 / w) wᵏ = w² L(w)` and
-- `K(w + 1) + K(w - 1) = 2 (K(w) + L'(w))`, and both `L` and `L'` satisfy `Decays`.
structure KernelTriple (k : ℕ) (K L L' : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ K {w | 0 < w.im}
  inversion {w : ℂ} (hw : 0 < w.im) : K (-1 / w) * w ^ k = w ^ 2 * L w
  difference {w : ℂ} (hw : 0 < w.im) : K (w + 1) + K (w - 1) = 2 * (K w + L' w)
  decays : Decays L ∧ Decays L'

end

-- The point `a + i t` has imaginary part `t`.
public lemma line_im (a t : ℝ) : (line a t).im = t := by simp [line]

private lemma line_re (a t : ℝ) : (line a t).re = a := by simp [line]

private lemma line_ne_zero {a t : ℝ} (ht : 0 < t) : line a t ≠ 0 :=
  fun h ↦ ht.ne' (by rw [← line_im a t, h, zero_im])

private lemma line_add (a b t : ℝ) : line a t + b = line (a + b) t := by
  simp only [line, ofReal_add]; ring

private lemma continuous_line (a : ℝ) : Continuous (line a) := by unfold line; fun_prop

private lemma hasDerivAt_line (a t : ℝ) : HasDerivAt (line a) I t :=
  (((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (a : ℂ)).congr_deriv (by simp)

-- The map `w ↦ -1 / w` preserves the upper half plane.
public lemma im_neg_one_div {w : ℂ} (hw : 0 < w.im) : 0 < (-1 / w).im := by
  have : (-1 / w).im = w.im / normSq w := by simp [neg_div, inv_im]
  rw [this]
  exact div_pos hw (normSq_pos.mpr fun h ↦ by simp [h] at hw)

/-! ### The four pieces are admissible -/

private lemma admissible_of_isBigO {t₀ : ℝ} {h z : ℝ → ℂ} (hc : ContinuousOn h (Ici t₀))
    (zc : ContinuousOn z (Ici t₀)) (hz : ∀ t, t₀ ≤ t → 0 < (z t).im)
    (hh : h =O[atTop] fun t ↦ rexp (-(π * t))) (hz1 : z =O[atTop] fun t : ℝ ↦ t)
    (hz2 : (fun t ↦ ((z t).im)⁻¹) =O[atTop] fun t : ℝ ↦ t) :
    Admissible (volume.restrict (Ioi t₀)) h z where
  weight := (hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  path := (zc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  im_pos := (ae_restrict_iff' measurableSet_Ioi).mpr
    (ae_of_all _ fun t (ht : t₀ < t) ↦ hz t ht.le)
  moment m n := by
    refine integrable_of_isBigO_exp_neg one_pos ((hc.norm.mul (zc.norm.pow m)).mul
      (((continuous_im.comp_continuousOn zc).inv₀ fun t ht ↦ (hz t ht).ne').pow n)) ?_
    have h1 := (hh.norm_left.mul (hz1.norm_left.pow m)).mul (hz2.pow n)
    refine h1.trans ?_
    have h2 : (fun t : ℝ ↦ t ^ (m + n)) =O[atTop] fun t : ℝ ↦ rexp ((π - 1) * t) :=
      (isLittleO_pow_exp_pos_mul_atTop (m + n) (by linarith [Real.two_le_pi])).isBigO
    refine ((isBigO_refl (fun t : ℝ ↦ rexp (-(π * t))) atTop).mul h2).congr
      (fun t ↦ by rw [pow_add, mul_assoc]) fun t ↦ ?_
    rw [← Real.exp_add]
    congr 1
    ring

private lemma Decays.comp_line {L : ℂ → ℂ} (hL : Decays L) (a : ℝ) :
    (fun t ↦ L (line a t)) =O[atTop] fun t ↦ rexp (-(π * t)) := by
  have h : Tendsto (line a) atTop (comap im atTop) :=
    tendsto_comap_iff.mpr (tendsto_id.congr fun t ↦ (line_im a t).symm)
  simpa only [Function.comp_def, line_im] using hL.isBigO.comp_tendsto h

private lemma continuousOn_inv_line (a : ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀) (k : ℕ) :
    ContinuousOn (fun t ↦ (line a t ^ k)⁻¹) (Ici t₀) :=
  ((continuous_line a).pow k).continuousOn.inv₀ fun _ ht ↦
    pow_ne_zero k (line_ne_zero (ht₀.trans_le ht))

private lemma Decays.continuousOn_line {L : ℂ → ℂ} (hL : Decays L) (a : ℝ) {t₀ : ℝ}
    (ht₀ : 0 < t₀) : ContinuousOn (fun t ↦ L (line a t)) (Ici t₀) :=
  hL.continuousOn.comp (continuous_line a).continuousOn fun t ht ↦ by
    rw [mem_ofPred_eq, line_im]; exact ht₀.trans_le ht

private lemma le_norm_line (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : t ≤ ‖line a t‖ := by
  simpa [line_im, abs_of_nonneg ht] using abs_im_le_norm (line a t)

private lemma Decays.admissible_arc {L : ℂ → ℂ} (hL : Decays L) (c : ℂ) (a e : ℝ) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (k : ℕ) :
    Admissible (volume.restrict (Ioi t₀)) (fun t ↦ c * ((line a t ^ k)⁻¹ * L (line a t)))
      (fun t ↦ e + -1 / line a t) := by
  have him : ∀ t, 0 < t → ((e : ℂ) + -1 / line a t).im = t / (a ^ 2 + t ^ 2) := fun t ht ↦ by
    rw [add_im, ofReal_im, zero_add, neg_div, neg_im, one_div, inv_im, line_im, normSq_apply,
      line_re, line_im]
    ring
  have h1 : (fun t ↦ (line a t ^ k)⁻¹) =O[atTop] fun _ ↦ (1 : ℝ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [norm_inv, norm_pow, norm_one, mul_one]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (ht.trans (le_norm_line a (by linarith))))
  refine admissible_of_isBigO (continuousOn_const.mul ((continuousOn_inv_line a ht₀ k).mul
    (hL.continuousOn_line a ht₀))) (continuousOn_const.add (continuousOn_const.div
    (continuous_line a).continuousOn fun t ht ↦ line_ne_zero (ht₀.trans_le ht)))
    (fun t ht ↦ ?_) ?_ ?_ ?_
  · rw [him t (ht₀.trans_le ht)]
    have := ht₀.trans_le ht
    positivity
  · simpa using (h1.mul (hL.comp_line a)).const_mul_left c
  · refine IsBigO.of_bound (|e| + 1) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [Real.norm_of_nonneg (by linarith)]
    have h2 : ‖-1 / line a t‖ ≤ 1 := by
      rw [norm_div, norm_neg, norm_one]
      exact div_le_one_of_le₀ (ht.trans (le_norm_line a (by linarith))) (norm_nonneg _)
    calc _ ≤ ‖(e : ℂ)‖ + ‖-1 / line a t‖ := norm_add_le _ _
      _ ≤ (|e| + 1) * 1 := by rw [norm_real, Real.norm_eq_abs, mul_one]; gcongr
      _ ≤ _ := by gcongr
  · refine IsBigO.of_bound (a ^ 2 + 1) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : 0 < t := by linarith
    rw [him t ht0, inv_div, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg ht0.le,
      div_le_iff₀ ht0]
    nlinarith [sq_nonneg a, mul_nonneg (sq_nonneg a) (show 0 ≤ t ^ 2 - 1 by nlinarith)]

private lemma Decays.admissible_vertical {L : ℂ → ℂ} (hL : Decays L) (c : ℂ) :
    Admissible (volume.restrict (Ioi 1)) (fun t ↦ c * L (line 0 t)) (line 0) := by
  have h1 : (fun t : ℝ ↦ t⁻¹) =O[atTop] fun t : ℝ ↦ t := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [norm_inv, one_mul, Real.norm_of_nonneg (by linarith)]
    exact (inv_le_one_of_one_le₀ ht).trans ht
  refine admissible_of_isBigO (continuousOn_const.mul (hL.continuousOn_line 0 one_pos))
    (continuous_line 0).continuousOn (fun t ht ↦ by rw [line_im]; linarith)
    ((hL.comp_line 0).const_mul_left c) ?_ (by simpa only [line_im] using h1)
  refine IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ ?_)
  simp [line]

/-! ### The Fourier transform exchanges `L` and `L'` -/

private lemma superpose_congr {t₀ : ℝ} {h z h' z' : ℝ → ℂ}
    (H : ∀ t, t₀ < t → h t = h' t ∧ z t = z' t) (s : ℝ) :
    superpose (volume.restrict (Ioi t₀)) h z s = superpose (volume.restrict (Ioi t₀)) h' z' s :=
  setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp only [(H t ht).1, (H t ht).2]

-- Let `L` and `L'` satisfy `Decays`, with `L'(w + 1) = L(w) = L'(w - 1)` in the upper half plane.
-- In dimension `2k` with `4 ∣ k`, the contour sum for `s = ‖x‖²` is a Schwartz function of `x`, and
-- its Fourier transform is the contour sum with `L` and `L'` exchanged.
public lemma exists_schwartzMap_contourSum {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {k : ℕ}
    (hV : Module.finrank ℝ V = 2 * k) (hk : 4 ∣ k) {L L' : ℂ → ℂ} (hL : Decays L)
    (hL' : Decays L') (h1 : ∀ w : ℂ, 0 < w.im → L' (w + 1) = L w)
    (h2 : ∀ w : ℂ, 0 < w.im → L' (w - 1) = L w) :
    ∃ f : 𝓢(V, ℂ), (∀ x, f x = contourSum k L L' (‖x‖ ^ 2)) ∧
      ∀ ξ, 𝓕 (fun x ↦ f x) ξ = contourSum k L' L (‖ξ‖ ^ 2) := by
  have a1 := hL.admissible_arc (-I) (-(1 / 2)) (-1) one_half_pos k
  have a2 := hL.admissible_arc (-I) (1 / 2) 1 one_half_pos k
  have a3 := hL.admissible_arc (2 * I) 0 0 one_pos k
  have a4 := hL'.admissible_vertical (2 * I)
  obtain ⟨g₁, hg₁⟩ := a1.exists_schwartzMap V
  obtain ⟨g₂, hg₂⟩ := a2.exists_schwartzMap V
  obtain ⟨g₃, hg₃⟩ := a3.exists_schwartzMap V
  obtain ⟨g₄, hg₄⟩ := a4.exists_schwartzMap V
  refine ⟨g₁ + g₂ + (g₃ + g₄), fun x ↦ by
    simp only [add_apply, hg₁, hg₂, hg₃, hg₄, contourSum], fun ξ ↦ ?_⟩
  have F : 𝓕 (fun x ↦ (g₁ + g₂ + (g₃ + g₄)) x) ξ = 𝓕 (fun x ↦ g₁ x) ξ + 𝓕 (fun x ↦ g₂ x) ξ +
      (𝓕 (fun x ↦ g₃ x) ξ + 𝓕 (fun x ↦ g₄ x) ξ) := by
    change (𝓕 (g₁ + g₂ + (g₃ + g₄)) : 𝓢(V, ℂ)) ξ =
      (𝓕 g₁ : 𝓢(V, ℂ)) ξ + (𝓕 g₂ : 𝓢(V, ℂ)) ξ + ((𝓕 g₃ : 𝓢(V, ℂ)) ξ + (𝓕 g₄ : 𝓢(V, ℂ)) ξ)
    rw [FourierTransform.fourier_add, FourierTransform.fourier_add, FourierTransform.fourier_add]
    rfl
  have hI : I ^ k = 1 := by
    obtain ⟨j, rfl⟩ := hk
    rw [pow_mul, I_pow_four, one_pow]
  have hI' : (-I) ^ k = 1 := by
    obtain ⟨j, rfl⟩ := hk
    rw [pow_mul, Even.neg_pow (by decide), I_pow_four, one_pow]
  have e1 : ∀ t, line (-(1 / 2)) t + 1 = line (1 / 2) t := fun t ↦ by
    simpa using line_add (-(1 / 2)) 1 t |>.trans (by norm_num)
  have e2 : ∀ t, line (1 / 2) t - 1 = line (-(1 / 2)) t := fun t ↦ by rw [← e1]; ring
  simp only [F, hg₁, hg₂, hg₃, hg₄, a1.fourier hV, a2.fourier hV, a3.fourier hV, a4.fourier hV,
    contourSum]
  rw [add_comm (superpose (volume.restrict (Ioi (1 / 2))) _ _ _), add_comm
    (superpose (volume.restrict (Ioi 1)) _ _ _)]
  congr 1 <;> congr 1 <;> refine superpose_congr (fun t ht ↦ ?_) _
  · have ht0 : 0 < t := one_half_pos.trans ht
    have n1 := line_ne_zero (a := -(1 / 2)) ht0
    have n2 := line_ne_zero (a := 1 / 2) ht0
    have hz : ((1 : ℝ) : ℂ) + -1 / line (1 / 2) t = line (-(1 / 2)) t / line (1 / 2) t := by
      rw [← e2]; field_simp; push_cast; ring
    have hL1 : L (line (1 / 2) t) = L' (line (-(1 / 2)) t) := by
      rw [← e2, h2 _ (by rwa [line_im])]
    rw [hz, hL1, div_div_eq_mul_div, div_pow, mul_pow, hI, one_mul]
    refine ⟨by field_simp, ?_⟩
    rw [← e1]; rw [← e1] at n2
    field_simp
    push_cast
    ring
  · have ht0 : 0 < t := one_half_pos.trans ht
    have n1 := line_ne_zero (a := -(1 / 2)) ht0
    have n2 := line_ne_zero (a := 1 / 2) ht0
    have hz : ((-1 : ℝ) : ℂ) + -1 / line (-(1 / 2)) t = line (1 / 2) t / -line (-(1 / 2)) t := by
      rw [← e1]; field_simp; push_cast; ring
    have hL1 : L (line (-(1 / 2)) t) = L' (line (1 / 2) t) := by
      rw [← e1, h1 _ (by rwa [line_im])]
    rw [hz, hL1, div_div_eq_mul_div, mul_neg, ← neg_mul, div_pow, mul_pow, hI', one_mul]
    refine ⟨by field_simp, ?_⟩
    rw [← e2]; rw [← e2] at n1
    field_simp
    push_cast
    ring
  · have n0 := line_ne_zero (a := 0) (one_pos.trans ht)
    rw [div_pow, hI]
    exact ⟨by ring, by push_cast; ring⟩
  · have n0 := line_ne_zero (a := 0) (one_pos.trans ht)
    have hz : I / (((0 : ℝ) : ℂ) + -1 / line 0 t) = -I * line 0 t := by
      field_simp; push_cast; ring
    rw [hz, mul_pow, hI', one_mul]
    refine ⟨by field_simp, by field_simp; push_cast; ring⟩

/-! ### Moving the contours to the imaginary axis -/

private lemma tendsto_sub_of_hasDerivAt {f A : ℝ → ℂ} {t₀ : ℝ}
    (hA : ∀ t, t₀ ≤ t → HasDerivAt A (f t) t) (hf : IntegrableOn f (Ioi t₀)) :
    Tendsto (fun T ↦ A T - A t₀) atTop (𝓝 (∫ t in Ioi t₀, f t)) := by
  refine (intervalIntegral_tendsto_integral_Ioi t₀ hf tendsto_id).congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with T hT
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hA t ?_) ?_
  · rw [id, uIcc_of_le hT] at ht
    exact ht.1
  · rw [id, intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact hf.mono_set Ioc_subset_Ioi_self

private lemma exists_primitive {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {w | 0 < w.im}) :
    ∃ P : ℂ → ℂ, ∀ w : ℂ, 0 < w.im → HasDerivAt P (f w) w := by
  obtain ⟨P, hP⟩ := (convex_halfSpace_im_gt 0).exists_forall_hasDerivWithinAt hf
  exact ⟨P, fun w hw ↦ (hP w hw).hasDerivAt
    ((isOpen_lt continuous_const continuous_im).mem_nhds hw)⟩

variable {k : ℕ} {K L L' : ℂ → ℂ} {s : ℝ} {P : ℂ → ℂ}

private lemma KernelTriple.hasDerivAt_primitive (H : KernelTriple k K L L')
    (hP : ∀ w : ℂ, 0 < w.im → HasDerivAt P (K w * cexp (π * I * s * w)) w) {u : ℂ}
    (hu : 0 < u.im) :
    HasDerivAt (fun u ↦ P (-1 / u)) ((u ^ k)⁻¹ * L u * cexp (π * I * s * (-1 / u))) u := by
  have h0 : u ≠ 0 := fun h ↦ hu.ne' (h ▸ zero_im)
  have h1 : K (-1 / u) = u ^ 2 * L u / u ^ k :=
    eq_div_of_mul_eq (pow_ne_zero k h0) (H.inversion hu)
  refine ((hP _ (im_neg_one_div hu)).comp u
    ((hasDerivAt_const u (-1)).div (hasDerivAt_id u) h0)).congr_deriv ?_
  rw [h1]
  field_simp
  ring

private lemma KernelTriple.tendsto_arc (H : KernelTriple k K L L') (hs : 0 ≤ s)
    (hP : ∀ w : ℂ, 0 < w.im → HasDerivAt P (K w * cexp (π * I * s * w)) w) (c : ℂ) (a e : ℝ)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Tendsto (fun T ↦ -I * c * cexp (π * I * s * e) * P (-1 / line a T) -
        -I * c * cexp (π * I * s * e) * P (-1 / line a t₀)) atTop
      (𝓝 (superpose (volume.restrict (Ioi t₀)) (fun t ↦ c * ((line a t ^ k)⁻¹ * L (line a t)))
        (fun t ↦ e + -1 / line a t) s)) := by
  refine tendsto_sub_of_hasDerivAt (A := fun T ↦ -I * c * cexp (π * I * s * e) * P (-1 / line a T))
    (fun t ht ↦ ?_) ((H.decays.1.admissible_arc c a e ht₀ k).integrable_term hs)
  have h1 := (H.hasDerivAt_primitive hP (u := line a t)
    (by rw [line_im]; exact ht₀.trans_le ht)).comp t (hasDerivAt_line a t)
  refine (h1.const_mul (-I * c * cexp (π * I * s * e))).congr_deriv ?_
  rw [mul_add, Complex.exp_add]
  linear_combination (-c * cexp (π * I * s * e) * ((line a t ^ k)⁻¹ * L (line a t)) *
    cexp (π * I * s * (-1 / line a t))) * I_sq

private lemma KernelTriple.tendsto_vertical (H : KernelTriple k K L L') (hs : 0 ≤ s)
    (hP : ∀ w : ℂ, 0 < w.im → HasDerivAt P (K w * cexp (π * I * s * w)) w) :
    Tendsto (fun T ↦ (cexp (-(π * I * s)) * P (line 0 T + 1) + cexp (π * I * s) * P (line 0 T - 1) -
        2 * P (line 0 T)) - (cexp (-(π * I * s)) * P (line 0 1 + 1) +
          cexp (π * I * s) * P (line 0 1 - 1) - 2 * P (line 0 1))) atTop
      (𝓝 (superpose (volume.restrict (Ioi 1)) (fun t ↦ 2 * I * L' (line 0 t)) (line 0) s)) := by
  refine tendsto_sub_of_hasDerivAt (A := fun T ↦ cexp (-(π * I * s)) * P (line 0 T + 1) +
    cexp (π * I * s) * P (line 0 T - 1) - 2 * P (line 0 T)) (fun t ht ↦ ?_)
    ((H.decays.2.admissible_vertical (2 * I)).integrable_term hs)
  have ht0 : 0 < (line 0 t).im := by rw [line_im]; linarith
  have h1 := ((hP (line 0 t + 1) (by simpa using ht0)).comp_add_const (line 0 t) 1).comp t
    (hasDerivAt_line 0 t)
  have h2 := ((hP (line 0 t - 1) (by simpa using ht0)).comp_sub_const (line 0 t) 1).comp t
    (hasDerivAt_line 0 t)
  have h3 := (hP (line 0 t) ht0).comp t (hasDerivAt_line 0 t)
  refine (((h1.const_mul (cexp (-(π * I * s)))).add (h2.const_mul (cexp (π * I * s)))).sub
    (h3.const_mul 2)).congr_deriv ?_
  have e1 : cexp (π * I * s * (line 0 t + 1)) = cexp (π * I * s) * cexp (π * I * s * line 0 t) := by
    rw [← Complex.exp_add]; ring_nf
  have e2 : cexp (π * I * s * (line 0 t - 1)) =
      cexp (-(π * I * s)) * cexp (π * I * s * line 0 t) := by
    rw [← Complex.exp_add]; ring_nf
  have e3 : cexp (-(π * I * s)) * cexp (π * I * s) = 1 := by rw [← Complex.exp_add]; simp
  rw [e1, e2]
  linear_combination (I * cexp (π * I * s * line 0 t)) * H.difference ht0 +
    ((K (line 0 t + 1) + K (line 0 t - 1)) * cexp (π * I * s * line 0 t) * I) * e3

/-- The contour sum as a limit of values of a primitive of `K(w) exp(π i s w)`. -/
private lemma KernelTriple.tendsto_contourSum (H : KernelTriple k K L L') (hs : 0 ≤ s)
    (hP : ∀ w : ℂ, 0 < w.im → HasDerivAt P (K w * cexp (π * I * s * w)) w) :
    Tendsto (fun T ↦ cexp (-(π * I * s)) * (P (line 1 T) - P (-1 / line (-(1 / 2)) T)) +
        cexp (π * I * s) * (P (line (-1) T) - P (-1 / line (1 / 2) T)) -
          2 * (P (line 0 T) - P (-1 / line 0 T))) atTop (𝓝 (contourSum k L L' s)) := by
  refine (((H.tendsto_arc hs hP (-I) (-(1 / 2)) (-1) one_half_pos).add
    (H.tendsto_arc hs hP (-I) (1 / 2) 1 one_half_pos)).add
    ((H.tendsto_arc hs hP (2 * I) 0 0 one_pos).add (H.tendsto_vertical hs hP))).congr fun T ↦ ?_
  have p1 : -1 / line (-(1 / 2)) (1 / 2) = line 1 1 := by
    rw [div_eq_iff (line_ne_zero one_half_pos)]
    simp only [line]; push_cast; linear_combination (-1 / 2 : ℂ) * I_sq
  have p2 : -1 / line (1 / 2) (1 / 2) = line (-1) 1 := by
    rw [div_eq_iff (line_ne_zero one_half_pos)]
    simp only [line]; push_cast; linear_combination (-1 / 2 : ℂ) * I_sq
  have p3 : -1 / line 0 1 = line 0 1 := by
    rw [div_eq_iff (line_ne_zero one_pos)]
    simp only [line]; push_cast; linear_combination (-1 : ℂ) * I_sq
  have q1 : ∀ T, line 0 T + 1 = line 1 T := fun T ↦ by simpa using line_add 0 1 T
  have q2 : ∀ T, line 0 T - 1 = line (-1) T := fun T ↦ by
    simpa [sub_eq_add_neg] using line_add 0 (-1) T
  have e1 : (π : ℂ) * I * s * ((-1 : ℝ) : ℂ) = -(π * I * s) := by push_cast; ring
  have e2 : (π : ℂ) * I * s * ((1 : ℝ) : ℂ) = π * I * s := by push_cast; ring
  have e3 : (π : ℂ) * I * s * ((0 : ℝ) : ℂ) = 0 := by push_cast; ring
  rw [p1, p2, p3, q1, q2, q1, q2, e1, e2, e3, Complex.exp_zero]
  linear_combination (cexp (-(π * I * s)) * (P (-1 / line (-(1 / 2)) T) - P (line 1 1)) +
    cexp (π * I * s) * (P (-1 / line (1 / 2) T) - P (line (-1) 1)) -
      2 * (P (-1 / line 0 T) - P (line 0 1))) * I_sq

private lemma norm_sub_le_of_horizontal {G g : ℂ → ℂ} {T M : ℝ}
    (hG : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt G (g (line x T)) (line x T))
    (hM : ∀ x ∈ Icc (-1 : ℝ) 1, ‖g (line x T)‖ ≤ M) {a b : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1)
    (hb : b ∈ Icc (-1 : ℝ) 1) : ‖G (line a T) - G (line b T)‖ ≤ M * 2 := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ line x T) 1 x := fun x ↦ by
    have := (ofRealCLM.hasDerivAt (x := x)).add_const (T * I : ℂ)
    exact this.congr_deriv (by simp)
  have h2 := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ ↦ G (line x T)) (f' := fun x ↦ g (line x T) * 1) (C := M)
    (fun x hx ↦ ((hG x hx).comp x (h1 x)).hasDerivWithinAt)
    (fun x hx ↦ by rw [mul_one]; exact hM x hx) hb ha
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hM a ha)))
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- Near `0` the primitive hardly changes along the images of horizontal segments. -/
private lemma KernelTriple.tendsto_cusp (H : KernelTriple k K L L') (hs : 0 ≤ s)
    (hP : ∀ w : ℂ, 0 < w.im → HasDerivAt P (K w * cexp (π * I * s * w)) w) {a : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) :
    Tendsto (fun T ↦ P (-1 / line a T) - P (-1 / line 0 T)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := H.decays.1.isBigO.bound
  have hlim : Tendsto (fun T : ℝ ↦ C * rexp (-(π * T)) * 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ rexp (-(π * T))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop Real.pi_pos)
    simpa using (h1.const_mul C).mul_const 2
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_comap.mp hC, eventually_ge_atTop 1] with T hC hT
  have hT0 : ∀ x, 0 < (line x T).im := fun x ↦ by rw [line_im]; linarith
  refine norm_sub_le_of_horizontal (G := fun u ↦ P (-1 / u))
    (g := fun u ↦ (u ^ k)⁻¹ * L u * cexp (π * I * s * (-1 / u)))
    (fun x _ ↦ H.hasDerivAt_primitive hP (hT0 x)) (fun x _ ↦ ?_) ha (by simp)
  have h1 := hC (line x T) (line_im x T)
  rw [line_im, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  have h2 : ‖(line x T ^ k)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (hT.trans (le_norm_line x (by linarith))))
  have h3 : ‖cexp (π * I * s * (-1 / line x T))‖ ≤ 1 := by
    rw [norm_cexp_pi_I, Real.exp_le_one_iff, neg_nonpos]
    have := im_neg_one_div (hT0 x)
    positivity
  calc _ = ‖(line x T ^ k)⁻¹‖ * ‖L (line x T)‖ * ‖cexp (π * I * s * (-1 / line x T))‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ 1 * (C * rexp (-(π * T))) * 1 :=
        mul_le_mul (mul_le_mul h2 h1 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _)
          (by rw [one_mul]; exact (norm_nonneg _).trans h1)
    _ = _ := by ring

-- Let `K`, `L` and `L'` satisfy `KernelTriple`. If `K(w) - K(w - 1) - c₁ exp(-2 π i w)` tends to
-- `c₀` as `Im w → ∞`, uniformly for `|Re w| ≤ 1`, then the contour sum has the value `c₀` at
-- `s = 0`.
public lemma contourSum_zero (H : KernelTriple k K L L') {c₀ c₁ : ℂ}
    (hK : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (-1 : ℝ) 1,
      ‖K (line x T) - K (line x T - 1) - (c₀ + c₁ * cexp (-(2 * π * I * line x T)))‖ ≤ ε) :
    contourSum k L L' 0 = c₀ := by
  obtain ⟨P, hP⟩ := exists_primitive (f := fun w ↦ K w * cexp (π * I * (0 : ℝ) * w))
    (H.differentiableOn.mul (by fun_prop))
  have hP' : ∀ w : ℂ, 0 < w.im → HasDerivAt P (K w) w := fun w hw ↦ by simpa using hP w hw
  have r1 := H.tendsto_cusp le_rfl hP (a := -(1 / 2)) (by norm_num)
  have r2 := H.tendsto_cusp le_rfl hP (a := 1 / 2) (by norm_num)
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  set G : ℂ → ℂ := fun w ↦ P w - P (w - 1) -
    (c₀ * w - c₁ / (2 * π * I) * cexp (-(2 * π * I * w))) with hG
  have r3 : Tendsto (fun T : ℝ ↦ G (line 1 T) - G (line 0 T)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hK (ε / 4) (by positivity), eventually_ge_atTop 1] with T hT hT1
    rw [dist_zero_right]
    refine lt_of_le_of_lt (norm_sub_le_of_horizontal (g := fun w ↦ K w - K (w - 1) -
      (c₀ + c₁ * cexp (-(2 * π * I * w)))) (fun x hx ↦ ?_) hT (by simp) (by simp))
      (by linarith : ε / 4 * 2 < ε)
    have hw : 0 < (line x T).im := by rw [line_im]; linarith
    have d1 := (hP' (line x T - 1) (by simpa using hw)).comp_sub_const (line x T) 1
    have d2 : HasDerivAt (fun w : ℂ ↦ cexp (-(2 * π * I * w)))
        (cexp (-(2 * π * I * line x T)) * -(2 * π * I)) (line x T) := by
      simpa using ((hasDerivAt_id (line x T)).const_mul (2 * π * I : ℂ)).neg.cexp
    have d3 : HasDerivAt (fun w : ℂ ↦ c₀ * w) c₀ (line x T) := by
      simpa using (hasDerivAt_id (line x T)).const_mul c₀
    refine (((hP' _ hw).sub d1).sub (d3.sub (d2.const_mul (c₁ / (2 * π * I))))).congr_deriv ?_
    field_simp
    ring
  have t1 := (((H.tendsto_contourSum le_rfl hP).add r1).add r2).sub r3
  simp only [add_zero, sub_zero] at t1
  refine tendsto_nhds_unique t1 (tendsto_const_nhds.congr fun T ↦ ?_)
  have q1 : line 1 T - 1 = line 0 T := by simpa [sub_eq_add_neg] using line_add 1 (-1) T
  have q2 : line 0 T - 1 = line (-1) T := by simpa [sub_eq_add_neg] using line_add 0 (-1) T
  have q3 : line 1 T = line 0 T + 1 := by rw [← q1]; ring
  have e1 : cexp (-(2 * π * I * line 1 T)) = cexp (-(2 * π * I * line 0 T)) := by
    rw [q3, mul_add, neg_add, Complex.exp_add, mul_one, Complex.exp_neg (2 * π * I),
      Complex.exp_two_pi_mul_I, inv_one, mul_one]
  simp only [hG, q1, q2, e1, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero]
  rw [q3]
  ring

-- Let `K`, `L` and `L'` satisfy `KernelTriple`, and let `s ≥ 0` with `s ≠ 2`. Let `K(w)` be the sum
-- of `(α w + β) exp(-2 π i w)` and a remainder whose product with `exp(π i s w)` tends to `0` as
-- `Im w → ∞`, uniformly for `|Re w| ≤ 1`, and which equals `i g(t)` at `w = i t`. If `σ g(t) ≥ 0`
-- for `t > 0` and `σ Re(β / κ - α / κ²) ≥ 0` for `κ = π i (s - 2)`, then `σ` times the real part of
-- the contour sum is nonnegative.
public lemma contourSum_sign (H : KernelTriple k K L L') (hs : 0 ≤ s) (hs2 : s ≠ 2) {α β : ℂ}
    (hR : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (-1 : ℝ) 1,
      ‖(K (line x T) - (α * line x T + β) * cexp (-(2 * π * I * line x T))) *
        cexp (π * I * s * line x T)‖ ≤ ε) {g : ℝ → ℝ} (σ : ℝ)
    (hg : ∀ t : ℝ, 0 < t →
      K (line 0 t) - (α * line 0 t + β) * cexp (-(2 * π * I * line 0 t)) = I * g t)
    (hσ : ∀ t : ℝ, 0 < t → 0 ≤ σ * g t)
    (hσ' : 0 ≤ σ * (β / (π * I * (s - 2)) - α / (π * I * (s - 2)) ^ 2).re) :
    0 ≤ σ * (contourSum k L L' s).re := by
  obtain ⟨P, hP⟩ := exists_primitive (f := fun w ↦ K w * cexp (π * I * s * w))
    (H.differentiableOn.mul (by fun_prop))
  set κ : ℂ := π * I * (s - 2) with hκ
  have hκ0 : κ ≠ 0 := by
    have : (s : ℂ) - 2 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hs2
    simp [hκ, Real.pi_ne_zero, this]
  -- the primitive of the principal part
  set E : ℂ → ℂ := fun w ↦ cexp (κ * w) * ((α * w + β) / κ - α / κ ^ 2) with hE
  have hE' : ∀ w, HasDerivAt E ((α * w + β) * cexp (κ * w)) w := fun w ↦ by
    have d1 : HasDerivAt (fun w ↦ cexp (κ * w)) (cexp (κ * w) * κ) w := by
      simpa using ((hasDerivAt_id w).const_mul κ).cexp
    have d2 : HasDerivAt (fun w ↦ (α * w + β) / κ - α / κ ^ 2) (α / κ) w := by
      simpa using ((((hasDerivAt_id w).const_mul α).add_const β).div_const κ).sub_const (α / κ ^ 2)
    refine (d1.mul d2).congr_deriv ?_
    field_simp
    ring
  set R : ℂ → ℂ := fun w ↦ (K w - (α * w + β) * cexp (-(2 * π * I * w))) * cexp (π * I * s * w)
    with hRdef
  have hQ : ∀ w : ℂ, 0 < w.im → HasDerivAt (fun w ↦ P w - E w) (R w) w := fun w hw ↦ by
    refine ((hP w hw).sub (hE' w)).congr_deriv ?_
    have : cexp (κ * w) = cexp (-(2 * π * I * w)) * cexp (π * I * s * w) := by
      rw [← Complex.exp_add, hκ]; ring_nf
    rw [this, hRdef]
    ring
  have hor : ∀ a ∈ Icc (-1 : ℝ) 1, Tendsto (fun T : ℝ ↦ (P (line a T) - E (line a T)) -
      (P (line 0 T) - E (line 0 T))) atTop (𝓝 0) := fun a ha ↦ by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hR (ε / 4) (by positivity), eventually_ge_atTop 1] with T hT hT1
    rw [dist_zero_right]
    exact lt_of_le_of_lt (norm_sub_le_of_horizontal (G := fun w ↦ P w - E w) (g := R)
      (fun x hx ↦ hQ _ (by rw [line_im]; linarith)) hT ha (by simp))
      (by linarith : ε / 4 * 2 < ε)
  have r1 := H.tendsto_cusp hs hP (a := -(1 / 2)) (by norm_num)
  have r2 := H.tendsto_cusp hs hP (a := 1 / 2) (by norm_num)
  -- the limit on the imaginary axis
  have t1 := (((H.tendsto_contourSum hs hP).add (r1.const_mul (cexp (-(π * I * s))))).add
    (r2.const_mul (cexp (π * I * s)))).sub (((hor 1 (by simp)).const_mul
      (cexp (-(π * I * s)))).add ((hor (-1) (by simp)).const_mul (cexp (π * I * s))))
  simp only [mul_zero, add_zero, sub_zero] at t1
  have hEper : ∀ T, cexp (-(π * I * s)) * E (line 1 T) + cexp (π * I * s) * E (line (-1) T) =
      2 * E (line 0 T) := fun T ↦ by
    have q1 : line 1 T = line 0 T + 1 := by simpa using (line_add 0 1 T).symm
    have q2 : line (-1) T = line 0 T - 1 := by
      simpa [sub_eq_add_neg] using (line_add 0 (-1) T).symm
    have e1 : cexp (κ * (line 0 T + 1)) = cexp (κ * line 0 T) * cexp (π * I * s) := by
      rw [show κ * (line 0 T + 1) = κ * line 0 T + π * I * s - 2 * π * I by rw [hκ]; ring,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, Complex.exp_add]
    have e2 : cexp (κ * (line 0 T - 1)) = cexp (κ * line 0 T) * cexp (-(π * I * s)) := by
      rw [show κ * (line 0 T - 1) = κ * line 0 T + -(π * I * s) + 2 * π * I by rw [hκ]; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.exp_add]
    have e3 : cexp (-(π * I * s)) * cexp (π * I * s) = 1 := by rw [← Complex.exp_add]; simp
    simp only [hE, q1, q2, e1, e2]
    linear_combination (2 * cexp (κ * line 0 T) * ((α * line 0 T + β) / κ - α / κ ^ 2)) * e3
  have t2 : Tendsto (fun T : ℝ ↦ (cexp (-(π * I * s)) + cexp (π * I * s) - 2) *
      ((P (line 0 T) - E (line 0 T)) - (P (line 0 T⁻¹) - E (line 0 T⁻¹)) - E (line 0 T⁻¹))) atTop
      (𝓝 (contourSum k L L' s)) := by
    refine t1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    have : -1 / line 0 T = line 0 T⁻¹ := by
      rw [div_eq_iff (line_ne_zero hT)]
      have : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
      simp only [line]
      push_cast
      linear_combination (-1 : ℂ) * I_sq - I ^ 2 * inv_mul_cancel₀ this
    rw [this]
    linear_combination hEper T
  -- the real part
  set c : ℝ := 2 - 2 * Real.cos (π * s) with hc
  have hc0 : 0 ≤ c := by linarith [Real.cos_le_one (π * s)]
  have hc' : cexp (-(π * I * s)) + cexp (π * I * s) - 2 = ((-c : ℝ) : ℂ) := by
    rw [hc]
    push_cast
    rw [Complex.two_cos]
    ring_nf
  have hE0 : Tendsto (fun T : ℝ ↦ c * (σ * (E (line 0 T⁻¹)).re)) atTop
      (𝓝 (c * (σ * (β / κ - α / κ ^ 2).re))) := by
    have h1 : Continuous fun t : ℝ ↦ (E (line 0 t)).re :=
      continuous_re.comp ((continuous_iff_continuousAt.mpr fun w ↦ (hE' w).continuousAt).comp
        (continuous_line 0))
    have h2 := (h1.tendsto 0).comp tendsto_inv_atTop_zero
    have h3 : E (line 0 0) = β / κ - α / κ ^ 2 := by simp [hE, line]
    rw [h3] at h2
    exact (h2.const_mul σ).const_mul c
  refine (mul_nonneg hc0 hσ').trans
    (le_of_tendsto_of_tendsto hE0 (((continuous_re.tendsto _).comp t2).const_mul σ) ?_)
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT0 : 0 < T⁻¹ := by positivity
  have hle : T⁻¹ ≤ T := (inv_le_one_of_one_le₀ hT).trans hT
  have hRg : ∀ t, 0 < t → R (line 0 t) * I = ((-(g t * rexp (-(π * s * t))) : ℝ) : ℂ) :=
    fun t ht ↦ by
      have h1 : cexp (π * I * s * line 0 t) = ((rexp (-(π * s * t)) : ℝ) : ℂ) := by
        rw [ofReal_exp]
        congr 1
        simp only [line]
        push_cast
        linear_combination (π * s * t : ℂ) * I_sq
      rw [hRdef]
      simp only
      rw [hg t ht, h1]
      push_cast
      linear_combination (g t * cexp (-(π * s * t)) : ℂ) * I_sq
  have hint : (P (line 0 T) - E (line 0 T)) - (P (line 0 T⁻¹) - E (line 0 T⁻¹)) =
      ((-∫ t in T⁻¹..T, g t * rexp (-(π * s * t)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_ofReal]
    symm
    have hpos : ∀ t ∈ uIcc T⁻¹ T, 0 < t := fun t ht ↦ by
      rw [uIcc_of_le hle] at ht; exact hT0.trans_le ht.1
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ P (line 0 t) - E (line 0 t)) (fun t ht ↦ ?_)
      (ContinuousOn.intervalIntegrable ?_)
    · rw [← hRg t (hpos t ht)]
      exact (hQ (line 0 t) (by rw [line_im]; exact hpos t ht)).comp t (hasDerivAt_line 0 t)
    · refine ContinuousOn.congr (f := fun t ↦ R (line 0 t) * I) ?_ fun t ht ↦
        (hRg t (hpos t ht)).symm
      refine ContinuousOn.mul ?_ continuousOn_const
      have hRc : ContinuousOn R {w | 0 < w.im} :=
        (H.differentiableOn.continuousOn.sub (by fun_prop)).mul (by fun_prop)
      exact hRc.comp (continuous_line 0).continuousOn fun t ht ↦ by
        rw [mem_ofPred_eq, line_im]; exact hpos t ht
  have hJ : 0 ≤ ∫ t in T⁻¹..T, σ * (g t * rexp (-(π * s * t))) :=
    intervalIntegral.integral_nonneg hle fun t ht ↦ by
      rw [← mul_assoc]
      exact mul_nonneg (hσ t (hT0.trans_le ht.1)) (Real.exp_pos _).le
  rw [intervalIntegral.integral_const_mul] at hJ
  simp only [Function.comp_apply]
  rw [hint, hc', re_ofReal_mul, sub_re, ofReal_re]
  nlinarith [mul_nonneg hc0 hJ]

end MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal
