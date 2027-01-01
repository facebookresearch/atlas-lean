/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`benchmark/level2/ma_proofbench_l2_21.lean` (MA-ProofBench, openbmb/ma-proofbench@31bab4c):
the homogeneous seminorm definition and the embedding statement. The ATLAS version extends
the embedding from the source's range `s ∈ (1/2, 1]` to `s ∈ (1/2, 3/2)`.
Authors: L. Pu et al.
Licensed under the MIT License.

Copyright (c) 2026 OpenBMB

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Homogeneous Sobolev embedding on the real line

For Schwartz functions, the homogeneous Sobolev seminorm of order `s ∈ (1/2, 3/2)` bounds
the Hölder seminorm of order `s - 1/2`.
-/

@[expose] public section

open MeasureTheory
open scoped FourierTransform

namespace MathlibExt.Analysis.Fourier.HomogeneousSobolevHolderEmbeddingWanted

/-- **Homogeneous Sobolev seminorm for the Hölder embedding.** For a real number $s$ and a
Schwartz function $f : \mathbb{R} \to \mathbb{C}$ with Fourier transform
$\hat f(\xi) = \int_{\mathbb{R}} e^{-2\pi i x \xi} f(x) \, dx$, the homogeneous Sobolev seminorm
of $f$ is
$$
\|f\|_{\dot H^s} = \left( \int_{\mathbb{R}} |\xi|^{2s} \, |\hat f(\xi)|^2 \, d\xi \right)^{1/2},
$$
where the integral is taken to be $0$ when the integrand is not integrable. -/
noncomputable def dotHSeminorm (s : ℝ) (f : SchwartzMap ℝ ℂ) : ℝ :=
  Real.sqrt (∫ ξ : ℝ, Real.rpow ‖ξ‖ (2 * s) * ‖(𝓕 f) ξ‖ ^ 2)

private lemma memLp_weighted {s : ℝ} (hs : -(1 / 2) < s) (g : SchwartzMap ℝ ℂ) :
    MemLp (fun ξ : ℝ ↦ ‖ξ‖ ^ s * ‖g ξ‖) 2 := by
  rcases lt_or_ge s 0 with hneg | hs₀
  · -- `-1/2 < s < 0`: `|ξ| ^ s` is square-integrable near `0`, and `≤ 1` away from it.
    obtain ⟨C, hC⟩ : ∃ C, ∀ ξ, ‖g ξ‖ ≤ C :=
      ⟨_, fun ξ ↦ by simpa using g.toBoundedContinuousFunction.norm_coe_le_norm ξ⟩
    have hr : -1 < 2 * s := by linarith
    have h0 : IntervalIntegrable (fun x : ℝ ↦ |x| ^ (2 * s)) volume 0 1 := by
      have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hr
      rw [intervalIntegrable_iff, Set.uIoc_of_le zero_le_one] at h ⊢
      exact h.congr_fun (fun x hx ↦ by simp only [abs_of_pos hx.1]) measurableSet_Ioc
    have h1 : IntervalIntegrable (fun x : ℝ ↦ |x| ^ (2 * s)) volume (-1) 0 := by
      rw [IntervalIntegrable.iff_comp_neg]
      simpa only [neg_neg, neg_zero, abs_neg] using h0.symm
    have hI2 : Integrable ((Set.Icc (-1 : ℝ) 1).indicator fun x : ℝ ↦ |x| ^ (2 * s)) :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1
        (h1.trans h0)).integrable_indicator measurableSet_Icc
    have hm : Measurable ((Set.Icc (-1 : ℝ) 1).indicator fun x : ℝ ↦ |x| ^ s) :=
      (by fun_prop : Measurable fun x : ℝ ↦ |x| ^ s).indicator measurableSet_Icc
    have hI : MemLp ((Set.Icc (-1 : ℝ) 1).indicator fun x : ℝ ↦ |x| ^ s) 2 := by
      refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 (hI2.congr (ae_of_all _ ?_))
      intro x
      by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
      · simp only [Set.indicator_of_mem hx]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
        congr 1
        push_cast
        ring
      · simp [Set.indicator_of_notMem hx]
    refine ((hI.const_mul C).add (g.memLp 2).norm).mono'
      (f := fun ξ ↦ ‖ξ‖ ^ s * ‖g ξ‖)
      (((by fun_prop : Measurable fun ξ : ℝ ↦ ‖ξ‖ ^ s).mul
        g.continuous.norm.measurable).aestronglyMeasurable) ?_
    refine ae_of_all _ fun ξ ↦ ?_
    change ‖‖ξ‖ ^ s * ‖g ξ‖‖ ≤ C * (Set.Icc (-1 : ℝ) 1).indicator (fun x : ℝ ↦ |x| ^ s) ξ + ‖g ξ‖
    rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    by_cases hξ : |ξ| ≤ 1
    · rw [Set.indicator_of_mem (abs_le.1 hξ)]
      have := mul_le_mul_of_nonneg_left (hC ξ) (Real.rpow_nonneg (abs_nonneg ξ) s)
      linarith [norm_nonneg (g ξ)]
    · rw [Set.indicator_of_notMem (show ξ ∉ Set.Icc (-1 : ℝ) 1 from fun h ↦ hξ (abs_le.2 h)),
        mul_zero, zero_add]
      have : |ξ| ^ s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge hξ) hneg.le
      calc |ξ| ^ s * ‖g ξ‖ ≤ 1 * ‖g ξ‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = ‖g ξ‖ := one_mul _
  · let xg := SchwartzMap.smulLeftCLM ℂ (fun ξ : ℝ ↦ ξ ^ ⌈s⌉₊) g
    refine ((g.memLp 2).norm.add (xg.memLp 2).norm).mono'
      (f := fun ξ ↦ ‖ξ‖ ^ s * ‖g ξ‖) (by fun_prop) ?_
    refine ae_of_all _ fun ξ ↦ ?_
    have h : ‖ξ‖ ^ s ≤ 1 + ‖ξ‖ ^ ⌈s⌉₊ := by
      by_cases hξ : ‖ξ‖ ≤ 1
      · linarith [Real.rpow_le_one (norm_nonneg ξ) hξ hs₀, pow_nonneg (norm_nonneg ξ) ⌈s⌉₊]
      · have h1 : ‖ξ‖ ^ s ≤ ‖ξ‖ ^ (⌈s⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hξ) (Nat.le_ceil s)
        rw [Real.rpow_natCast] at h1
        linarith
    change ‖‖ξ‖ ^ s * ‖g ξ‖‖ ≤ ‖g ξ‖ + ‖xg ξ‖
    rw [Real.norm_of_nonneg (by positivity), show xg ξ = ξ ^ ⌈s⌉₊ • g ξ from
      SchwartzMap.smulLeftCLM_apply_apply (by fun_prop) g ξ, norm_smul, norm_pow, ← one_add_mul]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
private lemma norm_sub_le_fourier_integral (f : SchwartzMap ℝ ℂ) (x y : ℝ) :
    ‖f x - f y‖ ≤ ∫ ξ : ℝ, ‖(𝐞 ((x - y) * ξ) : ℂ) - 1‖ * ‖(𝓕 f) ξ‖ := by
  let g := 𝓕 f
  let F (z ξ : ℝ) := (𝐞 (z * ξ) : ℂ) * g ξ
  have hF (z : ℝ) : Integrable (F z) := by
    refine (g.integrable (μ := volume)).norm.mono' ?_ (.of_forall fun ξ ↦ ?_)
    · dsimp [F]
      fun_prop
    · simp [F]
  have hinv (z : ℝ) : f z = ∫ ξ, F z ξ := calc
    f z = (𝓕⁻ g) z := by simp [g]
    _ = _ := by simp [SchwartzMap.fourierInv_coe, Real.fourierInv_eq,
      Circle.smul_def, F, mul_comm z]
  rw [hinv x, hinv y, ← integral_sub (hF x) (hF y)]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun ξ ↦ ?_))
  have hxy : x * ξ = (x - y) * ξ + y * ξ := by ring
  simp only [F, hxy, AddChar.map_add_eq_mul, Circle.coe_mul, ← sub_mul, norm_mul,
    ← sub_one_mul (↑(𝐞 ((x - y) * ξ)) : ℂ), Circle.norm_coe, mul_one, g]

/-- The change of variable in the squared kernel supplies the half power in the exponent. -/
private lemma sqrt_integral_dilate (K : ℝ → ℝ) (h : ℝ) :
    Real.sqrt (∫ ξ : ℝ, K (h * ξ) ^ 2) =
      ‖h‖ ^ (-(1 / 2 : ℝ)) * Real.sqrt (∫ ξ : ℝ, K ξ ^ 2) := by
  rw [Measure.integral_comp_mul_left (fun t ↦ K t ^ 2), smul_eq_mul,
    Real.sqrt_mul (abs_nonneg _), abs_inv, Real.sqrt_inv, Real.rpow_neg (norm_nonneg h),
    ← Real.sqrt_eq_rpow, Real.norm_eq_abs]

/-- **The homogeneous Sobolev seminorm controls the Hölder seminorm.** Let
$s \in (\tfrac12, \tfrac32)$, and for a Schwartz function $f : \mathbb{R} \to \mathbb{C}$ with
Fourier transform $\hat f$ let
$\|f\|_{\dot H^s} = \left( \int_{\mathbb{R}} |\xi|^{2s} |\hat f(\xi)|^2 \, d\xi \right)^{1/2}$
be its homogeneous Sobolev seminorm. There is a constant $C_3 > 0$ such that for every Schwartz
function $f : \mathbb{R} \to \mathbb{C}$,
$$
\sup_{x \ne y} \frac{|f(x) - f(y)|}{|x - y|^{s - \frac12}} \le C_3 \, \|f\|_{\dot H^s}.
$$

Source: MA-ProofBench (L. Pu et al., arXiv:2606.13782), Level II (Functional analysis; Linear
function spaces and their duals), `benchmark/level2/ma_proofbench_l2_21.lean` at
openbmb/ma-proofbench@31bab4c. The source states the embedding for $s \in (\tfrac12, 1]$, a
special case.
-/
theorem exists_holderSeminorm_le_mul_dotHSeminorm
    (s : ℝ) (hs : s ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)) :
    ∃ C3 > 0, ∀ f : SchwartzMap ℝ ℂ,
      sSup
          (Set.range
            (fun p : {xy : ℝ × ℝ // xy.1 ≠ xy.2} =>
              ‖f p.1.1 - f p.1.2‖ / Real.rpow ‖p.1.1 - p.1.2‖ (s - 1 / 2)))
        ≤ C3 * dotHSeminorm s f := by
  have hs₀ : 0 ≤ s := by linarith [hs.1]
  -- kernel `min 1 |t| * |t| ^ (-s)`: square-integrable exactly for `1/2 < s < 3/2`
  let K (t : ℝ) := min 1 |t| * |t| ^ (-s)
  have hK (t : ℝ) : 0 ≤ K t :=
    mul_nonneg (le_min zero_le_one (abs_nonneg t)) (Real.rpow_nonneg (abs_nonneg t) _)
  have hKm : Measurable K := by
    dsimp only [K]
    fun_prop
  have hK₂ : Integrable (fun t : ℝ ↦ K t ^ 2) := by
    have hr : -1 < 2 - 2 * s := by linarith [hs.2]
    have h0 : IntervalIntegrable (fun x : ℝ ↦ |x| ^ (2 - 2 * s)) volume 0 1 := by
      have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hr
      rw [intervalIntegrable_iff, Set.uIoc_of_le zero_le_one] at h ⊢
      exact h.congr_fun (fun x hx ↦ by simp only [abs_of_pos hx.1]) measurableSet_Ioc
    have h1 : IntervalIntegrable (fun x : ℝ ↦ |x| ^ (2 - 2 * s)) volume (-1) 0 := by
      rw [IntervalIntegrable.iff_comp_neg]
      simpa only [neg_neg, neg_zero, abs_neg] using h0.symm
    have hI : Integrable ((Set.Icc (-1 : ℝ) 1).indicator fun x : ℝ ↦ |x| ^ (2 - 2 * s)) :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1
        (h1.trans h0)).integrable_indicator measurableSet_Icc
    have hdim : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by
      simp only [Module.finrank_self, Nat.cast_one]
      linarith [hs.1]
    have hT : Integrable (fun t : ℝ ↦ (1 + ‖t‖) ^ (-(2 * s))) := integrable_one_add_norm hdim
    refine (hI.add (hT.const_mul 8)).mono' (hKm.pow_const 2).aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (hK t) 2)]
    have hTnn : 0 ≤ 8 * (1 + ‖t‖) ^ (-(2 * s)) := by positivity
    by_cases ht : |t| ≤ 1
    · have hmem : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 ht
      simp only [Pi.add_apply, Set.indicator_of_mem hmem]
      rcases eq_or_ne t 0 with rfl | ht0
      · have : K 0 = 0 := by simp [K]
        rw [this]
        have : (0 : ℝ) ≤ |(0 : ℝ)| ^ (2 - 2 * s) := Real.rpow_nonneg (abs_nonneg _) _
        nlinarith
      have hpos : 0 < |t| := abs_pos.2 ht0
      have hKt : K t = |t| ^ (1 - s) := by
        dsimp only [K]
        rw [min_eq_right ht, sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_one]
      have hsq : (|t| ^ (1 - s)) ^ (2 : ℕ) = |t| ^ (2 - 2 * s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]
        congr 1
        push_cast
        ring
      rw [hKt, hsq]
      linarith
    · have hT1 : 1 < |t| := lt_of_not_ge ht
      simp only [Pi.add_apply, zero_add,
        Set.indicator_of_notMem (show t ∉ Set.Icc (-1 : ℝ) 1 from fun h ↦ ht (abs_le.2 h))]
      have hKt : K t ^ 2 = (|t| ^ (2 * s))⁻¹ := by
        dsimp only [K]
        rw [min_eq_left hT1.le, one_mul, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t),
          show -s * ((2 : ℕ) : ℝ) = -(2 * s) by push_cast; ring, Real.rpow_neg (abs_nonneg t)]
      have hmono : (1 + ‖t‖) ^ (2 * s) ≤ 8 * |t| ^ (2 * s) := by
        rw [Real.norm_eq_abs]
        calc (1 + |t|) ^ (2 * s) ≤ (2 * |t|) ^ (2 * s) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
          _ = 2 ^ (2 * s) * |t| ^ (2 * s) := Real.mul_rpow (by norm_num) (abs_nonneg t)
          _ ≤ 8 * |t| ^ (2 * s) := by
            gcongr
            calc (2 : ℝ) ^ (2 * s) ≤ 2 ^ (3 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hs.2])
              _ = 8 := by norm_num
      have hA : 0 < |t| ^ (2 * s) := Real.rpow_pos_of_pos (by linarith) _
      have hB : 0 < (1 + ‖t‖) ^ (2 * s) := Real.rpow_pos_of_pos (by positivity) _
      rw [hKt, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖t‖), ← div_eq_mul_inv,
        inv_eq_one_div, div_le_div_iff₀ hA hB]
      linarith
  let A := Real.sqrt (∫ t : ℝ, K t ^ 2)
  refine ⟨2 * Real.pi * (A + 1), by dsimp [A]; positivity, fun f ↦ ?_⟩
  apply csSup_le
  · exact ⟨_, ⟨⟨(0, 1), zero_ne_one⟩, rfl⟩⟩
  rintro _ ⟨⟨⟨x, y⟩, hxy⟩, rfl⟩
  dsimp only
  let h := x - y
  have hh : h ≠ 0 := sub_ne_zero.mpr hxy
  have hh₀ : 0 < ‖h‖ := norm_pos_iff.mpr hh
  let G (ξ : ℝ) := ‖ξ‖ ^ s * ‖(𝓕 f) ξ‖
  have hG (ξ : ℝ) : 0 ≤ G ξ := by dsimp [G]; positivity
  have hG₂ : MemLp G 2 := memLp_weighted (s := s) (by linarith) (𝓕 f)
  have hKh : MemLp (fun ξ ↦ K (h * ξ)) 2 :=
    (memLp_two_iff_integrable_sq (hKm.comp (measurable_id.const_mul h)).aestronglyMeasurable).2
      (hK₂.comp_mul_left' hh)
  have hcs : (∫ ξ : ℝ, K (h * ξ) * G ξ) ≤
      (‖h‖ ^ (-(1 / 2 : ℝ)) * A) * dotHSeminorm s f := by
    have hsq (ξ : ℝ) : G ξ ^ 2 = ‖ξ‖ ^ (2 * s) * ‖(𝓕 f) ξ‖ ^ 2 := by
      dsimp only [G]
      rw [mul_pow, mul_comm 2 s, ← Real.rpow_mul_natCast (norm_nonneg ξ)]
      norm_num
    rw [← sqrt_integral_dilate K h]
    simpa only [← Real.sqrt_eq_rpow, Real.rpow_two, hsq, dotHSeminorm, Real.rpow_eq_pow] using
      integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (.of_forall fun ξ ↦ hK (h * ξ)) (.of_forall hG)
        (by simpa using hKh) (by simpa using hG₂)
  have hchar (t : ℝ) : ‖(𝐞 t : ℂ) - 1‖ ≤ 2 * Real.pi * (K t * |t| ^ s) := by
    rcases eq_or_ne t 0 with rfl | ht0
    · have he : (𝐞 (0 : ℝ) : ℂ) = 1 := by simp
      rw [he, sub_self, norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (hK 0) (Real.rpow_nonneg (abs_nonneg _) _))
    have hpos : 0 < |t| := abs_pos.2 ht0
    have hKt : K t * |t| ^ s = min 1 |t| := by
      dsimp only [K]
      rw [mul_assoc, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [hKt]
    have h1 : ‖(𝐞 t : ℂ) - 1‖ ≤ 2 * Real.pi * ‖t‖ := by
      simpa only [Real.fourierChar_apply, mul_comm Complex.I, norm_mul,
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        using Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * t)
    have h2 : ‖(𝐞 t : ℂ) - 1‖ ≤ 2 := by
      simpa [← one_add_one_eq_two] using norm_sub_le (𝐞 t : ℂ) 1
    rcases le_total 1 |t| with h3 | h3
    · rw [min_eq_left h3]
      linarith [Real.two_le_pi]
    · rw [min_eq_right h3, ← Real.norm_eq_abs]
      exact h1
  have hbound : ‖f x - f y‖ ≤ 2 * Real.pi * ‖h‖ ^ s * (∫ ξ : ℝ, K (h * ξ) * G ξ) := by
    refine (norm_sub_le_fourier_integral f x y).trans ?_
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg
    · exact .of_forall fun ξ ↦ by positivity
    · exact (hKh.integrable_mul hG₂).const_mul _
    · filter_upwards with ξ
      calc
        _ ≤ (2 * Real.pi * (K (h * ξ) * |h * ξ| ^ s)) * ‖(𝓕 f) ξ‖ :=
          mul_le_mul_of_nonneg_right (hchar (h * ξ)) (norm_nonneg _)
        _ = _ := by
          rw [abs_mul, Real.mul_rpow (abs_nonneg h) (abs_nonneg ξ)]
          dsimp only [G]
          simp only [Real.norm_eq_abs]
          ring
  change ‖f x - f y‖ / ‖h‖ ^ (s - 1 / 2) ≤ _
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hh₀ _)).2
  calc
    _ ≤ _ := hbound
    _ ≤ 2 * Real.pi * ‖h‖ ^ s * ((‖h‖ ^ (-(1 / 2 : ℝ)) * A) * dotHSeminorm s f) := by
      gcongr
    _ = 2 * Real.pi * A * dotHSeminorm s f * ‖h‖ ^ (s - 1 / 2) := by
      rw [sub_eq_add_neg, Real.rpow_add hh₀]
      ring
    _ ≤ _ := by
      have : 0 ≤ dotHSeminorm s f := Real.sqrt_nonneg _
      gcongr
      linarith

end MathlibExt.Analysis.Fourier.HomogeneousSobolevHolderEmbeddingWanted
