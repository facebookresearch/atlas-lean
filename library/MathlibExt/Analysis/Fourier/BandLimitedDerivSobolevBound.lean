/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`benchmark/level2/ma_proofbench_l2_00.lean` (openbmb/ma-proofbench, commit 31bab4c7):
the homogeneous Sobolev seminorm definition and the Bernstein inequality statement.
Authors: L. Pu et al. (MA-ProofBench). Licensed under the MIT License.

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

-- Supply the complex normed ring instance used by `deriv` in the source statement.
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# A Bernstein inequality for band-limited Schwartz functions

The homogeneous Sobolev seminorm bounds the supremum of the derivative of a Schwartz
function whose Fourier transform is supported in a bounded interval.
-/

@[expose] public section

open MeasureTheory Set
open scoped FourierTransform

namespace MathlibExt.Analysis.Fourier.BandLimitedDerivSobolevBoundWanted

/-- **Homogeneous Sobolev seminorm (band-limited derivative bound).** For
$s \in \mathbb{R}$ and a Schwartz function $f : \mathbb{R} \to \mathbb{C}$ with Fourier transform
$\hat f(\xi) = \int_{\mathbb{R}} f(x) e^{-2\pi i x\xi}\,dx$, the homogeneous Sobolev seminorm of
order $s$ is
$$\|f\|_{\dot H^s} = \left(\int_{\mathbb{R}} |\xi|^{2s}\, |\hat f(\xi)|^2\,d\xi\right)^{1/2},$$
where the integral is taken to be $0$ when its integrand is not integrable. -/
noncomputable def dotHSeminorm (s : ℝ) (f : SchwartzMap ℝ ℂ) : ℝ :=
  Real.sqrt (∫ ξ : ℝ, Real.rpow ‖ξ‖ (2 * s) * ‖(𝓕 f) ξ‖ ^ 2)

private theorem norm_deriv_le_fourier_moment (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    ‖deriv f x‖ ≤ 2 * Real.pi * ∫ ξ : ℝ, ‖ξ‖ * ‖(𝓕 f) ξ‖ := by
  let d := SchwartzMap.derivCLM ℝ ℂ f
  have hinv := d.continuous.fourierInv_fourier_eq d.integrable (𝓕 d).integrable
  calc
    ‖deriv f x‖ = ‖𝓕 (𝓕 (deriv f)) (-x)‖ := by
      rw [← Real.fourierInv_eq_fourier_neg]
      exact congrArg (fun g : ℝ → ℂ ↦ ‖g x‖) hinv.symm
    _ ≤ ∫ ξ : ℝ, ‖𝓕 (deriv f) ξ‖ := Real.norm_fourier_le_integral_norm _ _
    _ = _ := by
      rw [Real.fourier_deriv f.integrable f.differentiable d.integrable, ← integral_const_mul]
      congr 1
      funext ξ
      simp [mul_assoc, SchwartzMap.fourier_coe]

/-- **Bernstein-type bound for the derivative of a band-limited Schwartz function.** Let
$s \in (-\tfrac12, \tfrac32)$. For a Schwartz function $f : \mathbb{R} \to \mathbb{C}$ write
$\hat f(\xi) = \int_{\mathbb{R}} f(x) e^{-2\pi i x\xi}\,dx$ for its Fourier transform and
$\|f\|_{\dot H^s} = \left(\int_{\mathbb{R}} |\xi|^{2s} |\hat f(\xi)|^2\,d\xi\right)^{1/2}$ for
its homogeneous Sobolev seminorm. There is a constant $C_1 > 0$ such that for every real
$A \ge 0$ and every Schwartz function $f : \mathbb{R} \to \mathbb{C}$ with $\hat f(\xi) = 0$
whenever $|\xi| > A$,
$$\sup_{x \in \mathbb{R}} |f'(x)| \le C_1 A^{3/2 - s}\, \|f\|_{\dot H^s}.$$
The cited statement takes $s \in (\tfrac12, 1]$, which is a special case.

Source: MA-ProofBench (L. Pu et al., arXiv:2606.13782), Level II (Functional analysis; Linear
function spaces and their duals), `benchmark/level2/ma_proofbench_l2_00.lean` at
openbmb/ma-proofbench@31bab4c.
-/
public theorem norm_deriv_le_rpow_mul_dotHSeminorm_of_fourier_support_Icc
    (s : ℝ) (hs : s ∈ Set.Ioo (-(1 / 2) : ℝ) (3 / 2)) :
    ∃ C1 > 0, ∀ (A : NNReal),
      ∀ f : SchwartzMap ℝ ℂ,
        Function.support (fun ξ : ℝ => (𝓕 f) ξ) ⊆ Set.Icc (-(A : ℝ)) (A : ℝ) →
          sSup (Set.range (fun x : ℝ => ‖deriv (fun y : ℝ => f y) x‖)) ≤
            C1 * Real.rpow (A : ℝ) (3 / 2 - s) *
              dotHSeminorm s f := by
  have hd : 0 < 3 - 2 * s := by linarith [hs.2]
  refine ⟨2 * Real.pi * Real.sqrt (2 / (3 - 2 * s)),
    mul_pos (by positivity) (Real.sqrt_pos.2 (div_pos two_pos hd)), ?_⟩
  intro A f hsupp
  have hA : (0 : ℝ) ≤ A := A.coe_nonneg
  let band := Icc (-(A : ℝ)) (A : ℝ)
  let μ := volume.restrict band
  let u (ξ : ℝ) : ℝ := ‖ξ‖ ^ (1 - s)
  let g (ξ : ℝ) : ℝ := ‖ξ‖ ^ s * ‖(𝓕 f) ξ‖
  have hout (ξ : ℝ) (hξ : ξ ∉ band) : (𝓕 f) ξ = 0 :=
    Function.notMem_support.mp (fun h ↦ hξ (hsupp h))
  have hmeas (r : ℝ) : Measurable (fun ξ : ℝ => ‖ξ‖ ^ r) := measurable_norm.pow_const r
  -- `‖ξ‖ ^ r` is integrable on the band for `r > -1`.
  have hpowInt (r : ℝ) (hr : -1 < r) :
      IntegrableOn (fun ξ : ℝ => ‖ξ‖ ^ r) (Icc (-(A : ℝ)) (A : ℝ)) := by
    have h1 : IntegrableOn (fun ξ : ℝ => ξ ^ r) (Icc 0 (A : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hA).1
        (intervalIntegral.intervalIntegrable_rpow' hr)
    have h2 : IntegrableOn (fun ξ : ℝ => (-ξ) ^ r) (Icc (-(A : ℝ)) 0) := by
      have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := (A : ℝ)) hr).comp_mul_left
        (c := -1)
      simp only [div_neg, div_one, neg_one_mul, neg_zero] at h
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).1 h.symm
    rw [← Icc_union_Icc_eq_Icc (by linarith : -(A : ℝ) ≤ 0) hA]
    refine IntegrableOn.union (h2.congr_fun (fun ξ hξ => ?_) measurableSet_Icc)
      (h1.congr_fun (fun ξ hξ => ?_) measurableSet_Icc)
    · change (-ξ) ^ r = ‖ξ‖ ^ r
      rw [Real.norm_eq_abs, abs_of_nonpos hξ.2]
    · change ξ ^ r = ‖ξ‖ ^ r
      rw [Real.norm_eq_abs, abs_of_nonneg hξ.1]
  -- Its integral over the band.
  have hpowVal (r : ℝ) (hr : -1 < r) :
      (∫ ξ in Icc (-(A : ℝ)) (A : ℝ), ‖ξ‖ ^ r) = 2 * (A : ℝ) ^ (r + 1) / (r + 1) := by
    have hind : (∫ x, (Icc (-(A : ℝ)) (A : ℝ)).indicator (fun ξ : ℝ => ‖ξ‖ ^ r) x) =
        ∫ x, (Icc 0 (A : ℝ)).indicator (fun t : ℝ => t ^ r) |x| := by
      congr 1
      funext x
      simp only [Set.indicator_apply, mem_Icc, abs_nonneg, true_and, abs_le, Real.norm_eq_abs]
    have hset : Ioi (0 : ℝ) ∩ Icc 0 (A : ℝ) = Ioc 0 (A : ℝ) := by
      ext x
      simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.le, h.2⟩⟩
    rw [← integral_indicator measurableSet_Icc, hind, integral_comp_abs,
      setIntegral_indicator measurableSet_Icc, hset, ← intervalIntegral.integral_of_le hA,
      integral_rpow (Or.inl hr), Real.zero_rpow (by linarith : r + 1 ≠ 0)]
    ring
  have hu : MemLp u 2 μ := by
    refine (memLp_two_iff_integrable_sq (hmeas _).aestronglyMeasurable).2 ?_
    refine (hpowInt (2 - 2 * s) (by linarith [hs.2])).congr_fun (fun ξ _ => ?_) measurableSet_Icc
    change ‖ξ‖ ^ (2 - 2 * s) = (‖ξ‖ ^ (1 - s)) ^ 2
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg ξ)]
    congr 1
    ring
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact band).exists_bound_of_continuousOn
    (𝓕 f).continuous.continuousOn
  have hgm : Measurable g := (hmeas s).mul (𝓕 f).continuous.norm.measurable
  have hg : MemLp g 2 μ := by
    refine (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).2 ?_
    refine Integrable.mono' ((hpowInt (2 * s) (by linarith [hs.1])).mul_const (M ^ 2))
      (hgm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
    have hb : ‖(𝓕 f) ξ‖ ≤ M := hM ξ hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (‖ξ‖ ^ s * ‖(𝓕 f) ξ‖) ^ 2 ≤ ‖ξ‖ ^ (2 * s) * M ^ 2
    rw [mul_pow, mul_comm (2 : ℝ) s, Real.rpow_mul (norm_nonneg ξ), Real.rpow_two]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (sq_nonneg _)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := u) (g := g) (.of_forall fun ξ ↦ Real.rpow_nonneg (norm_nonneg ξ) _)
    (.of_forall fun ξ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg ξ) s) (norm_nonneg _))
    (by simpa using hu) (by simpa using hg)
  have hug (ξ : ℝ) : u ξ * g ξ = ‖ξ‖ * ‖(𝓕 f) ξ‖ := by
    change ‖ξ‖ ^ (1 - s) * (‖ξ‖ ^ s * ‖(𝓕 f) ξ‖) = _
    rw [← mul_assoc, ← Real.rpow_add' (norm_nonneg ξ) (by rw [sub_add_cancel]; exact one_ne_zero),
      sub_add_cancel, Real.rpow_one]
  have hU : (∫ ξ in band, u ξ ^ (2 : ℝ)) = 2 * (A : ℝ) ^ (3 - 2 * s) / (3 - 2 * s) := by
    have hv := hpowVal (2 - 2 * s) (by linarith [hs.2])
    rw [show (2 - 2 * s) + 1 = 3 - 2 * s by ring] at hv
    rw [← hv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    change (‖ξ‖ ^ (1 - s)) ^ (2 : ℝ) = ‖ξ‖ ^ (2 - 2 * s)
    rw [← Real.rpow_mul (norm_nonneg ξ)]
    congr 1
    ring
  have henergy : Real.sqrt (∫ ξ in band, g ξ ^ 2) = dotHSeminorm s f := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun ξ hξ ↦ by simp [g, hout ξ hξ])]
    unfold dotHSeminorm
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    dsimp only [g]
    rw [mul_pow, ← Real.rpow_mul_natCast (norm_nonneg ξ), Nat.cast_ofNat, mul_comm s]
    rfl
  have hmoment : (∫ ξ : ℝ, ‖ξ‖ * ‖(𝓕 f) ξ‖) ≤
      Real.sqrt (2 / (3 - 2 * s)) * (A : ℝ) ^ (3 / 2 - s) * dotHSeminorm s f := by
    calc
      _ = ∫ ξ in band, ‖ξ‖ * ‖(𝓕 f) ξ‖ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero (fun ξ hξ ↦ by simp [hout ξ hξ])).symm
      _ = ∫ ξ in band, u ξ * g ξ := by simp only [hug]
      _ ≤ (∫ ξ in band, u ξ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫ ξ in band, g ξ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := h
      _ = _ := by
        rw [hU, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        simp only [Real.rpow_two]
        rw [henergy, show 2 * (A : ℝ) ^ (3 - 2 * s) / (3 - 2 * s) =
            2 / (3 - 2 * s) * (A : ℝ) ^ (3 - 2 * s) by ring,
          Real.sqrt_mul (div_pos two_pos hd).le, Real.sqrt_eq_rpow ((A : ℝ) ^ (3 - 2 * s)),
          ← Real.rpow_mul hA]
        congr 3
        ring
  apply csSup_le (range_nonempty _)
  rintro _ ⟨x, rfl⟩
  calc
    _ ≤ _ := norm_deriv_le_fourier_moment f x
    _ ≤ 2 * Real.pi * (Real.sqrt (2 / (3 - 2 * s)) * (A : ℝ) ^ (3 / 2 - s) * dotHSeminorm s f) :=
      mul_le_mul_of_nonneg_left hmoment (by positivity)
    _ = _ := by
      rw [Real.rpow_eq_pow]
      ring

end MathlibExt.Analysis.Fourier.BandLimitedDerivSobolevBoundWanted
