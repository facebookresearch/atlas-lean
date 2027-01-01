/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CohnElkiesMagicFunctionsOWR782Problem004CohnElkiesFunctionDimEightHolds
import MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal.Signs

/-!
# The magic function in dimension 24

This file defines `cohnElkiesFunctionDimTwentyFour` (a function meeting the criteria of the
Cohn-Elkies linear programming bound exists on `ℝ²⁴` for the radius `2`) and proves that such a
function exists.

Oberwolfach workshop Gitter und Anwendungen (2005), A. Kumar (with H. Cohn): does a function exist
that meets the criteria of the Cohn-Elkies linear programming bound exactly for `n = 24`, `r = 2`
and for `n = 8`, `r = √2`, which would prove that the Leech lattice and `E₈` give the densest sphere
packings?

## Main results

* `cohnElkiesFunctionDimTwentyFour_holds`: there is a radial Schwartz function `f` on `ℝ²⁴` with
  `f(0) = f̂(0) = 1`, `f(x) ≤ 0` for `‖x‖ ≥ 2` and `f̂ ≥ 0`.

The theorem is due to H. Cohn, A. Kumar, S. D. Miller, D. Radchenko and M. Viazovska, The sphere
packing problem in dimension 24, Ann. of Math. (2) 185 (2017), arXiv:1603.06518, and is formalized
here. The proof uses the modules of
`MathlibExt/Analysis/CohnElkiesMagicFunctionDimTwentyFour/Internal`: `GaussianSuperposition` and
`ContourSum` on radial Schwartz functions given by contour integrals, `LevelTwoForms`, `Expansions`,
`ImaginaryAxis`, `AxisInequality` and `CuspEstimates` on modular forms, and `Kernels` and `Signs` on
the kernels of the magic function.
-/

namespace MathlibExt.Analysis.CohnElkiesMagicFunctionsOWR782Problem004Wanted

/-!
Source: A. Kumar (with H. Cohn), in Gitter und Anwendungen, Oberwolfach Reports 2 (2005), no. 1, p.
36, DOI 10.4171/OWR/2005/01. UnsolvedMath record UM-30000163 (`OWR-782-004`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The Cohn-Elkies criteria (Theorem 4 of the source abstract): a Schwartz function `f` with `f(0) =
f̂(0) > 0`, `f(x) ≤ 0` for `|x| ≥ r` and `f̂ ≥ 0`, normalized to `f(0) = f̂(0) = 1`; `f̂(ξ) = ∫ f(x)
e^{-2πi⟨x, ξ⟩} dx` (Mathlib's `𝓕`, the papers' normalization) must be real and nonnegative. Both
constructions are radial, so radiality is included.
-/

open FourierTransform

@[expose] public section

/-- Dimension `24`, radius `2`: a Cohn-Elkies function proving the optimality of the Leech lattice
packing exists. -/
def cohnElkiesFunctionDimTwentyFour : Prop :=
  ∃ f : SchwartzMap (EuclideanSpace ℝ (Fin 24)) ℝ, IsCohnElkiesFunction 2 f

end

open Complex MeasureTheory Filter
open scoped Topology Real SchwartzMap ComplexConjugate
open MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal

section RealPart

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Fourier transform of the complex conjugate of a function. -/
private lemma fourier_conj (f : V → ℂ) (ξ : V) :
    𝓕 (fun x ↦ conj (f x)) ξ = conj (𝓕 f (-ξ)) := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
  congr with v
  simp [Circle.smul_def, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]

/-- If a Schwartz function has a radial Fourier transform, then the Fourier transform of a real
multiple of its real part is the same multiple of the real part of its Fourier transform. -/
private lemma exists_real_part (F : 𝓢(V, ℂ)) {C : ℝ → ℂ}
    (hC : ∀ ξ, 𝓕 (fun x ↦ F x) ξ = C (‖ξ‖ ^ 2)) (r : ℝ) :
    ∃ f : 𝓢(V, ℝ), (∀ x, f x = r * (F x).re) ∧
      Continuous (fun ξ ↦ (𝓕 (fun x ↦ (f x : ℂ)) ξ).re) ∧
        ∀ ξ, 𝓕 (fun x ↦ (f x : ℂ)) ξ = ((r * (C (‖ξ‖ ^ 2)).re : ℝ) : ℂ) := by
  set f : 𝓢(V, ℝ) := r • SchwartzMap.postcompCLM (𝕜 := ℝ) reCLM F with hf
  have hf' : ∀ x, f x = r * (F x).re := fun x ↦ rfl
  set G : 𝓢(V, ℂ) := ((r / 2 : ℝ) : ℂ) •
    (F + SchwartzMap.postcompCLM (𝕜 := ℝ) conjCLE.toContinuousLinearMap F) with hG
  have hG' : (fun x ↦ (f x : ℂ)) = G := by
    funext x
    have : G x = ((r / 2 : ℝ) : ℂ) * (F x + conj (F x)) := rfl
    rw [this, hf', Complex.add_conj]
    push_cast
    ring
  have hF : ∀ ξ, 𝓕 (fun x ↦ (f x : ℂ)) ξ = ((r * (C (‖ξ‖ ^ 2)).re : ℝ) : ℂ) := fun ξ ↦ by
    have h1 : (𝓕 (SchwartzMap.postcompCLM (𝕜 := ℝ) conjCLE.toContinuousLinearMap F) : 𝓢(V, ℂ)) ξ =
        conj (C (‖ξ‖ ^ 2)) := by
      have := fourier_conj (fun x ↦ F x) ξ
      rw [hC, norm_neg] at this
      exact this
    have h2 : (𝓕 F : 𝓢(V, ℂ)) ξ = C (‖ξ‖ ^ 2) := hC ξ
    rw [hG']
    change (𝓕 G : 𝓢(V, ℂ)) ξ = _
    rw [hG, FourierTransform.fourier_smul, FourierTransform.fourier_add, smul_apply, add_apply,
      h1, h2, Complex.add_conj, smul_eq_mul]
    push_cast
    ring
  refine ⟨f, hf', ?_, hF⟩
  rw [hG']
  exact continuous_re.comp (𝓕 G : 𝓢(V, ℂ)).continuous

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma nonneg_of_forall_one_lt {g : V → ℝ} (hg : Continuous g) {x : V}
    (h : ∀ a : ℝ, 1 < a → 0 ≤ g (a • x)) : 0 ≤ g x := by
  have h1 : Tendsto (fun a : ℝ ↦ g (a • x)) (𝓝[>] 1) (𝓝 (g ((1 : ℝ) • x))) :=
    ((hg.comp (by fun_prop : Continuous fun a : ℝ ↦ a • x)).tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_smul] at h1
  exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall fun a ha ↦ h a ha)

end RealPart

/--
Resolved true: Cohn, Kumar, Miller, Radchenko and Viazovska constructed the analogous radial
Schwartz function on `ℝ²⁴` with `f(0) = f̂(0) = 1`, `f(x) ≤ 0` for `|x| ≥ 2` and `f̂ ≥ 0`, proving
that the Leech lattice gives the densest sphere packing in dimension 24. Source: A. Kumar (with H.
Cohn), in Gitter und Anwendungen, Oberwolfach Reports 2 (2005), no. 1, p. 36, DOI
10.4171/OWR/2005/01; resolution: H. Cohn, A. Kumar, S. D. Miller, D. Radchenko and M. Viazovska, The
sphere packing problem in dimension 24, Ann. of Math. (2) 185 (2017), arXiv:1603.06518, Section 4
(proof of Theorem 1.1): the radial Schwartz function f on ℝ²⁴ constructed there has f(0) = f̂(0) = 1
and satisfies the hypotheses of the linear programming bound, Theorem 1.2, with r = 2 (f(x) ≤ 0 for
|x| ≥ 2, f̂ ≥ 0), where f̂(y) = ∫ f(x) e^{-2πi⟨x, y⟩} dx, https://arxiv.org/abs/1603.06518.
-/
public theorem cohnElkiesFunctionDimTwentyFour_holds : cohnElkiesFunctionDimTwentyFour := by
  obtain ⟨hL, hL'⟩ := (kernelTriple (432 / π ^ 2)).decays
  obtain ⟨F, hF, hF'⟩ := exists_schwartzMap_contourSum (V := EuclideanSpace ℝ (Fin 24)) (k := 12)
    finrank_euclideanSpace_fin (by norm_num) hL hL' (fun w hw ↦ kernelL_add_one _ hw)
    (fun w hw ↦ kernelL_sub_one _ hw)
  obtain ⟨f, hf, hc, hf'⟩ := exists_real_part F hF' (-(π / 113218560))
  have hπ := Real.pi_pos
  have h0 : -(π / 113218560) * (-113218560 / π : ℂ).re = 1 := by
    rw [show (-113218560 / π : ℂ) = ((-113218560 / π : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
    field_simp
  refine ⟨f, fun x y hxy ↦ by rw [hf, hf, hF, hF, hxy], ?_, ?_, fun x hx ↦ ?_, fun ξ ↦ ?_⟩
  · rw [hf, hF, norm_zero, zero_pow two_ne_zero, contourSum_kernel_zero, h0]
  · have h1 := contourSum_kernel_zero (-(432 / π ^ 2))
    rw [neg_neg] at h1
    rw [hf', norm_zero, zero_pow two_ne_zero, h1, h0, ofReal_one]
  · have h1 : 0 ≤ -f x := by
      refine nonneg_of_forall_one_lt (g := fun x ↦ -f x) f.continuous.neg fun a ha ↦ ?_
      have h2 : 4 < ‖a • x‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        have : 2 < a * ‖x‖ := by nlinarith
        nlinarith
      have h3 := contourSum_plus_nonneg h2
      rw [hf, hF]
      have : 0 < π / 113218560 := by positivity
      nlinarith
    linarith
  · refine ⟨by rw [hf', ofReal_im], ?_⟩
    have key : ∀ ξ : EuclideanSpace ℝ (Fin 24), ‖ξ‖ ^ 2 ≠ 2 →
        0 ≤ (𝓕 (fun x ↦ (f x : ℂ)) ξ).re := fun ξ hξ ↦ by
      rw [hf', ofReal_re]
      rcases eq_or_ne ξ 0 with rfl | h0'
      · have h1 := contourSum_kernel_zero (-(432 / π ^ 2))
        rw [neg_neg] at h1
        rw [norm_zero, zero_pow two_ne_zero, h1, h0]
        exact zero_le_one
      · have h1 := contourSum_minus_nonpos (by positivity : 0 < ‖ξ‖ ^ 2) hξ
        have : 0 < π / 113218560 := by positivity
        nlinarith
    by_cases hξ : ‖ξ‖ ^ 2 = 2
    · refine nonneg_of_forall_one_lt hc fun a ha ↦ key _ ?_
      rw [norm_smul, mul_pow, hξ, Real.norm_of_nonneg (by linarith)]
      nlinarith
    · exact key ξ hξ

end MathlibExt.Analysis.CohnElkiesMagicFunctionsOWR782Problem004Wanted
